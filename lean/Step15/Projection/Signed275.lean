module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3850 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2369741/2500000), (4983491/2500000), (1966667/1250000)⟩],
    .empty⟩

theorem checked3850 : row3850.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 0 := by decide +kernel

def row3851 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9578067/10000000), (4971487/2500000), (161639/100000)⟩],
    .empty⟩

theorem checked3851 : row3851.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 1 := by decide +kernel

def row3852 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9491317/10000000), (19483073/10000000), (1652343/1000000)⟩],
    .empty⟩

theorem checked3852 : row3852.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 2 := by decide +kernel

def row3853 : ProjectionRecord :=
  ⟨.defect,
    [⟨(379183/400000), (4785423/2500000), (16903039/10000000)⟩],
    .empty⟩

theorem checked3853 : row3853.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 3 := by decide +kernel

def row3854 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4745393/5000000), (4756891/2500000), (17459349/10000000)⟩],
    .empty⟩

theorem checked3854 : row3854.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 4 := by decide +kernel

def row3855 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4748361/5000000), (18903193/10000000), (17997597/10000000)⟩,
     ⟨(1195359/2000000), (272419/250000), (11090883/10000000)⟩],
    .empty⟩

theorem checked3855 : row3855.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 5 := by decide +kernel

def row3856 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1897851/2000000), (18753103/10000000), (18501211/10000000)⟩,
     ⟨(6166991/10000000), (5338499/5000000), (2306531/2000000)⟩],
    .empty⟩

theorem checked3856 : row3856.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 6 := by decide +kernel

def row3857 : ProjectionRecord :=
  ⟨.defect,
    [⟨(76553/80000), (18580571/10000000), (592859/312500)⟩,
     ⟨(6344203/10000000), (10469763/10000000), (37187/31250)⟩],
    .empty⟩

theorem checked3857 : row3857.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 7 := by decide +kernel

def row3858 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2452323/2500000), (1838919/1000000), (19410041/10000000)⟩,
     ⟨(3253553/5000000), (411113/400000), (1220369/1000000)⟩],
    .empty⟩

theorem checked3858 : row3858.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 8 := by decide +kernel

def row3859 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1003459/1000000), (18173663/10000000), (9904949/5000000)⟩,
     ⟨(832621/1250000), (10075441/10000000), (12469427/10000000)⟩],
    .empty⟩

theorem checked3859 : row3859.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 9 := by decide +kernel

def row3860 : ProjectionRecord :=
  ⟨.defect,
    [⟨(510389/500000), (1119299/625000), (10072797/5000000)⟩,
     ⟨(6718763/10000000), (9860573/10000000), (2496089/2000000)⟩],
    .empty⟩

theorem checked3860 : row3860.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 10 := by decide +kernel

def row3861 : ProjectionRecord :=
  ⟨.live,
    [⟨(10366399/10000000), (704953/400000), (20444143/10000000)⟩,
     ⟨(338307/500000), (9638171/10000000), (12466657/10000000)⟩,
     ⟨(6410793/10000000), (9106751/10000000), (11312459/10000000)⟩,
     ⟨(3191863/5000000), (1810711/2000000), (2803023/2500000)⟩,
     ⟨(6381699/10000000), (4524673/5000000), (560219/500000)⟩,
     ⟨(6381547/10000000), (2262257/2500000), (56019/50000)⟩,
     ⟨(199423/312500), (2262251/2500000), (2800939/2500000)⟩,
     ⟨(1276307/2000000), (4524501/5000000), (11203753/10000000)⟩],
    .live ⟨⟨(4971862378588695511/11180929284687500000), (6209066906098804489/13509519295859375000)⟩, ⟨(35778973711/39868798928), (172921846987/159475195712)⟩, ⟨(1276307/2000000), (4524501/5000000), (11203753/10000000)⟩⟩⟩

theorem checked3861 : row3861.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 11 := by decide +kernel

def row3862 : ProjectionRecord :=
  ⟨.live,
    [⟨(10509029/10000000), (17319627/10000000), (20704853/10000000)⟩,
     ⟨(6760947/10000000), (9408979/10000000), (2464217/2000000)⟩,
     ⟨(1281479/2000000), (8859629/10000000), (11160643/10000000)⟩,
     ⟨(1594867/2500000), (352307/400000), (2211489/2000000)⟩,
     ⟨(3188653/5000000), (4401723/5000000), (5524633/5000000)⟩,
     ⟨(6377139/10000000), (1760623/2000000), (11048631/10000000)⟩,
     ⟨(3188563/5000000), (880309/1000000), (5524291/5000000)⟩,
     ⟨(51017/80000), (550193/625000), (5524289/5000000)⟩],
    .live ⟨⟨(4875123172338695511/11084190078437500000), (6209066906098804489/13412532008359375000)⟩, ⟨(35469408251/39868798928), (171680409707/159475195712)⟩, ⟨(51017/80000), (550193/625000), (5524289/5000000)⟩⟩⟩

theorem checked3862 : row3862.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 12 := by decide +kernel

def row3863 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(10610797/10000000), (3399423/2000000), (20878119/10000000)⟩,
     ⟨(6630197/10000000), (1144437/1250000), (11882611/10000000)⟩],
    .empty⟩

theorem checked3863 : row3863.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed275 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[19]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3850, checked3850⟩
  | ⟨1, _⟩ => ⟨row3851, checked3851⟩
  | ⟨2, _⟩ => ⟨row3852, checked3852⟩
  | ⟨3, _⟩ => ⟨row3853, checked3853⟩
  | ⟨4, _⟩ => ⟨row3854, checked3854⟩
  | ⟨5, _⟩ => ⟨row3855, checked3855⟩
  | ⟨6, _⟩ => ⟨row3856, checked3856⟩
  | ⟨7, _⟩ => ⟨row3857, checked3857⟩
  | ⟨8, _⟩ => ⟨row3858, checked3858⟩
  | ⟨9, _⟩ => ⟨row3859, checked3859⟩
  | ⟨10, _⟩ => ⟨row3860, checked3860⟩
  | ⟨11, _⟩ => ⟨row3861, checked3861⟩
  | ⟨12, _⟩ => ⟨row3862, checked3862⟩
  | ⟨13, _⟩ => ⟨row3863, checked3863⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection

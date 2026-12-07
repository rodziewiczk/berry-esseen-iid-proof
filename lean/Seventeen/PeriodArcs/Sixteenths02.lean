module
public import integration.PeriodArcTable
@[expose] public section
namespace Sharp.Seventeen.PeriodArcs
open Sharp.HighFrequency
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def row32 : ArcTable 17 := ⟨2, some (968017/250000000), some (4662941/1000000000), some (1166421/40000000)⟩
theorem row32_ok : row32.check := by decide +kernel
def row33 : ArcTable 17 := ⟨33/16, some (3993469/1000000000), some (610647/125000000), some (16229211/500000000)⟩
theorem row33_ok : row33.check := by decide +kernel
def row34 : ArcTable 17 := ⟨17/8, some (82381/20000000), some (5130161/1000000000), some (8993743/250000000)⟩
theorem row34_ok : row34.check := by decide +kernel
def row35 : ArcTable 17 := ⟨35/16, some (4248981/1000000000), some (5400837/1000000000), some (39704071/1000000000)⟩
theorem row35_ok : row35.check := by decide +kernel
def row36 : ArcTable 17 := ⟨9/4, some (4383459/1000000000), some (1140093/200000000), some (43752133/1000000000)⟩
theorem row36_ok : row36.check := by decide +kernel
def row37 : ArcTable 17 := ⟨37/16, some (4522733/1000000000), some (1508133/250000000), some (47949183/1000000000)⟩
theorem row37_ok : row37.check := by decide +kernel
def row38 : ArcTable 17 := ⟨19/8, some (4667011/1000000000), some (3200343/500000000), some (10493419/200000000)⟩
theorem row38_ok : row38.check := by decide +kernel
def row39 : ArcTable 17 := ⟨39/16, some (301033/62500000), some (6808879/1000000000), some (1433129/25000000)⟩
theorem row39_ok : row39.check := by decide +kernel
def row40 : ArcTable 17 := ⟨5/2, some (2485767/500000000), some (3630641/500000000), some (3909301/62500000)⟩
theorem row40_ok : row40.check := by decide +kernel
def row41 : ArcTable 17 := ⟨41/16, some (5132373/1000000000), some (1552457/200000000), some (34157297/500000000)⟩
theorem row41_ok : row41.check := by decide +kernel
def row42 : ArcTable 17 := ⟨21/8, some (662409/125000000), some (4158237/500000000), some (4656867/62500000)⟩
theorem row42_ok : row42.check := by decide +kernel
def row43 : ArcTable 17 := ⟨43/16, some (5472537/1000000000), some (8928849/1000000000), some (81361393/1000000000)⟩
theorem row43_ok : row43.check := by decide +kernel
def row44 : ArcTable 17 := ⟨11/4, some (1413123/250000000), some (9604087/1000000000), some (17800523/200000000)⟩
theorem row44_ok : row44.check := by decide +kernel
def row45 : ArcTable 17 := ⟨45/16, some (5839587/1000000000), some (2069437/200000000), some (97629939/1000000000)⟩
theorem row45_ok : row45.check := by decide +kernel
def row46 : ArcTable 17 := ⟨23/8, some (1508523/250000000), some (2790809/250000000), some (26926629/250000000)⟩
theorem row46_ok : row46.check := by decide +kernel
def row47 : ArcTable 17 := ⟨47/16, some (6236389/1000000000), some (12057377/1000000000), some (11953111/100000000)⟩
theorem row47_ok : row47.check := by decide +kernel
end Sharp.Seventeen.PeriodArcs

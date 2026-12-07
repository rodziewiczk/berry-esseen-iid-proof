module
public import integration.PeriodArcTable
@[expose] public section
namespace Sharp.Eighteen.PeriodArcs
open Sharp.HighFrequency
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def row32 : ArcTable 18 := ⟨2, some (113391/40000000), some (685057/200000000), some (13209079/500000000)⟩
theorem row32_ok : row32.check := by decide +kernel
def row33 : ArcTable 18 := ⟨33/16, some (1463431/500000000), some (449363/125000000), some (29624001/1000000000)⟩
theorem row33_ok : row33.check := by decide +kernel
def row34 : ArcTable 18 := ⟨17/8, some (302219/100000000), some (1891509/500000000), some (33057539/1000000000)⟩
theorem row34_ok : row34.check := by decide +kernel
def row35 : ArcTable 18 := ⟨35/16, some (624179/200000000), some (3992249/1000000000), some (7342633/200000000)⟩
theorem row35_ok : row35.check := by decide +kernel
def row36 : ArcTable 18 := ⟨9/4, some (805783/250000000), some (1056381/250000000), some (40583537/1000000000)⟩
theorem row36_ok : row36.check := by decide +kernel
def row37 : ArcTable 18 := ⟨37/16, some (3329093/1000000000), some (35047/7812500), some (44802961/1000000000)⟩
theorem row37_ok : row37.check := by decide +kernel
def row38 : ArcTable 18 := ⟨19/8, some (3438947/1000000000), some (955423/200000000), some (769183/15625000)⟩
theorem row38_ok : row38.check := by decide +kernel
def row39 : ArcTable 18 := ⟨39/16, some (1776441/500000000), some (1275629/250000000), some (135003/2500000)⟩
theorem row39_ok : row39.check := by decide +kernel
def row40 : ArcTable 18 := ⟨5/2, some (3671097/1000000000), some (2733079/500000000), some (7393647/125000000)⟩
theorem row40_ok : row40.check := by decide +kernel
def row41 : ArcTable 18 := ⟨41/16, some (3793861/1000000000), some (2936119/500000000), some (64835187/1000000000)⟩
theorem row41_ok : row41.check := by decide +kernel
def row42 : ArcTable 18 := ⟨21/8, some (980341/250000000), some (6325187/1000000000), some (35461993/500000000)⟩
theorem row42_ok : row42.check := by decide +kernel
def row43 : ArcTable 18 := ⟨43/16, some (810771/200000000), some (6829813/1000000000), some (15535303/200000000)⟩
theorem row43_ok : row43.check := by decide +kernel
def row44 : ArcTable 18 := ⟨11/4, some (1047899/250000000), some (7390791/1000000000), some (21306667/250000000)⟩
theorem row44_ok : row44.check := by decide +kernel
def row45 : ArcTable 18 := ⟨45/16, some (2167471/500000000), some (8013117/1000000000), some (93771029/1000000000)⟩
theorem row45_ok : row45.check := by decide +kernel
def row46 : ArcTable 18 := ⟨23/8, some (140129/31250000), some (2175477/250000000), some (103754489/1000000000)⟩
theorem row46_ok : row46.check := by decide +kernel
def row47 : ArcTable 18 := ⟨47/16, some (4639469/1000000000), some (9462397/1000000000), some (577317/5000000)⟩
theorem row47_ok : row47.check := by decide +kernel
end Sharp.Eighteen.PeriodArcs

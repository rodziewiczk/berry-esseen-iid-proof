module
public import integration.PeriodArcTable
@[expose] public section
namespace Sharp.Step16.PeriodArcs
open Sharp.HighFrequency
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def row32 : ArcTable 16 := ⟨2, some (5292171/1000000000), some (3176249/500000000), some (32486801/1000000000)⟩
theorem row32_ok : row32.check := by decide +kernel
def row33 : ArcTable 16 := ⟨33/16, some (85189/15625000), some (6643369/1000000000), some (35886803/1000000000)⟩
theorem row33_ok : row33.check := by decide +kernel
def row34 : ArcTable 16 := ⟨17/8, some (5617403/1000000000), some (6962079/1000000000), some (19748167/500000000)⟩
theorem row34_ok : row34.check := by decide +kernel
def row35 : ArcTable 16 := ⟨35/16, some (57883/10000000), some (913987/125000000), some (21654407/500000000)⟩
theorem row35_ok : row35.check := by decide +kernel
def row36 : ArcTable 16 := ⟨9/4, some (5965033/1000000000), some (3848207/500000000), some (47441453/1000000000)⟩
theorem row36_ok : row36.check := by decide +kernel
def row37 : ArcTable 16 := ⟨37/16, some (76849/12500000), some (507463/62500000), some (51751073/1000000000)⟩
theorem row37_ok : row37.check := by decide +kernel
def row38 : ArcTable 16 := ⟨19/8, some (6337223/1000000000), some (4292379/500000000), some (56373313/1000000000)⟩
theorem row38_ok : row38.check := by decide +kernel
def row39 : ArcTable 16 := ⟨39/16, some (816653/125000000), some (9096629/1000000000), some (30663541/500000000)⟩
theorem row39_ok : row39.check := by decide +kernel
def row40 : ArcTable 16 := ⟨5/2, some (6736233/1000000000), some (603711/62500000), some (13327513/200000000)⟩
theorem row40_ok : row40.check := by decide +kernel
def row41 : ArcTable 16 := ⟨41/16, some (868337/125000000), some (10277529/1000000000), some (72517357/1000000000)⟩
theorem row41_ok : row41.check := by decide +kernel
def row42 : ArcTable 16 := ⟨21/8, some (716487/100000000), some (1095577/100000000), some (153968/1953125)⟩
theorem row42_ok : row42.check := by decide +kernel
def row43 : ArcTable 16 := ⟨43/16, some (7391127/1000000000), some (5849633/500000000), some (10724311/125000000)⟩
theorem row43_ok : row43.check := by decide +kernel
def row44 : ArcTable 16 := ⟨11/4, some (7625861/1000000000), some (12512573/1000000000), some (23384783/250000000)⟩
theorem row44_ok : row44.check := by decide +kernel
def row45 : ArcTable 16 := ⟨45/16, some (7869643/1000000000), some (13400631/1000000000), some (10239629/100000000)⟩
theorem row45_ok : row45.check := by decide +kernel
def row46 : ArcTable 16 := ⟨23/8, some (507673/62500000), some (14368417/1000000000), some (112469211/1000000000)⟩
theorem row46_ok : row46.check := by decide +kernel
def row47 : ArcTable 16 := ⟨47/16, some (1677139/200000000), some (481903/31250000), some (124423047/1000000000)⟩
theorem row47_ok : row47.check := by decide +kernel
end Sharp.Step16.PeriodArcs

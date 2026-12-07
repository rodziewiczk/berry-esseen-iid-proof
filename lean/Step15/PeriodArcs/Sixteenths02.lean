module
public import integration.PeriodArcTable
@[expose] public section
namespace Sharp.Step15.PeriodArcs
open Sharp.HighFrequency
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def row32 : ArcTable 15 := ⟨2, some (361877/50000000), some (8660817/1000000000), some (7315559/200000000)⟩
theorem row32_ok : row32.check := by decide +kernel
def row33 : ArcTable 15 := ⟨33/16, some (3723997/500000000), some (9040993/1000000000), some (2004647/50000000)⟩
theorem row33_ok : row33.check := by decide +kernel
def row34 : ArcTable 15 := ⟨17/8, some (1533071/200000000), some (9455037/1000000000), some (4380839/100000000)⟩
theorem row34_ok : row34.check := by decide +kernel
def row35 : ArcTable 15 := ⟨35/16, some (7889871/1000000000), some (9906523/1000000000), some (1908689/40000000)⟩
theorem row35_ok : row35.check := by decide +kernel
def row36 : ArcTable 15 := ⟨9/4, some (8121849/1000000000), some (2599841/250000000), some (51970633/1000000000)⟩
theorem row36_ok : row36.check := by decide +kernel
def row37 : ArcTable 15 := ⟨37/16, some (1672339/200000000), some (1709/156250), some (56407189/1000000000)⟩
theorem row37_ok : row37.check := by decide +kernel
def row38 : ArcTable 15 := ⟨19/8, some (344389/40000000), some (11525261/1000000000), some (12229603/200000000)⟩
theorem row38_ok : row38.check := by decide +kernel
def row39 : ArcTable 15 := ⟨39/16, some (2216569/250000000), some (6083339/500000000), some (8276459/125000000)⟩
theorem row39_ok : row39.check := by decide +kernel
def row40 : ArcTable 15 := ⟨5/2, some (9131727/1000000000), some (12866319/1000000000), some (35878233/500000000)⟩
theorem row40_ok : row40.check := by decide +kernel
def row41 : ArcTable 15 := ⟨41/16, some (9406649/1000000000), some (545151/40000000), some (38828629/500000000)⟩
theorem row41_ok : row41.check := by decide +kernel
def row42 : ArcTable 15 := ⟨21/8, some (9691321/1000000000), some (361469/25000000), some (1682121/20000000)⟩
theorem row42_ok : row42.check := by decide +kernel
def row43 : ArcTable 15 := ⟨43/16, some (624137/62500000), some (7680781/500000000), some (18239149/200000000)⟩
theorem row43_ok : row43.check := by decide +kernel
def row44 : ArcTable 15 := ⟨11/4, some (10291731/1000000000), some (16341487/1000000000), some (49529609/500000000)⟩
theorem row44_ok : row44.check := by decide +kernel
def row45 : ArcTable 15 := ⟨45/16, some (5304329/500000000), some (17403329/1000000000), some (10804921/100000000)⟩
theorem row45_ok : row45.check := by decide +kernel
def row46 : ArcTable 15 := ⟨23/8, some (10937279/1000000000), some (18551847/1000000000), some (118274767/1000000000)⟩
theorem row46_ok : row46.check := by decide +kernel
def row47 : ArcTable 15 := ⟨47/16, some (11278133/1000000000), some (9895871/500000000), some (32593599/250000000)⟩
theorem row47_ok : row47.check := by decide +kernel
end Sharp.Step15.PeriodArcs

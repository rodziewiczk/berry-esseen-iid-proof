module
public import integration.PeriodArcTable
@[expose] public section
namespace Sharp.Step16.PeriodArcs
open Sharp.HighFrequency
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def row80 : ArcTable 16 := ⟨5, some (5429891/200000000), some (5975919/50000000), none⟩
theorem row80_ok : row80.check := by decide +kernel
def row81 : ArcTable 16 := ⟨81/16, some (881429/31250000), some (62542473/500000000), none⟩
theorem row81_ok : row81.check := by decide +kernel
def row82 : ArcTable 16 := ⟨41/8, some (7326263/250000000), some (130824031/1000000000), none⟩
theorem row82_ok : row82.check := by decide +kernel
def row83 : ArcTable 16 := ⟨83/16, some (15223507/500000000), some (13691577/100000000), none⟩
theorem row83_ok : row83.check := by decide +kernel
def row84 : ArcTable 16 := ⟨21/4, some (15816383/500000000), some (17882963/125000000), none⟩
theorem row84_ok : row84.check := by decide +kernel
def row85 : ArcTable 16 := ⟨85/16, some (1314539/40000000), some (74720367/500000000), none⟩
theorem row85_ok : row85.check := by decide +kernel
def row86 : ArcTable 16 := ⟨43/8, some (4267539/125000000), some (78028689/500000000), none⟩
theorem row86_ok : row86.check := by decide +kernel
def row87 : ArcTable 16 := ⟨87/16, some (17732227/500000000), some (6517039/40000000), none⟩
theorem row87_ok : row87.check := by decide +kernel
def row88 : ArcTable 16 := ⟨11/2, some (18418533/500000000), some (170061247/1000000000), none⟩
theorem row88_ok : row88.check := by decide +kernel
def row89 : ArcTable 16 := ⟨89/16, some (19130717/500000000), some (35534123/200000000), none⟩
theorem row89_ok : row89.check := by decide +kernel
def row90 : ArcTable 16 := ⟨45/8, some (19868491/500000000), some (46362539/250000000), none⟩
theorem row90_ok : row90.check := by decide +kernel
def row91 : ArcTable 16 := ⟨91/16, some (10316143/250000000), some (38720513/200000000), none⟩
theorem row91_ok : row91.check := by decide +kernel
def row92 : ArcTable 16 := ⟨23/4, some (10711331/250000000), some (50540789/250000000), none⟩
theorem row92_ok : row92.check := by decide +kernel
def row93 : ArcTable 16 := ⟨93/16, some (22240159/500000000), some (211175141/1000000000), none⟩
theorem row93_ok : row93.check := by decide +kernel
def row94 : ArcTable 16 := ⟨47/8, some (11542663/250000000), some (220691669/1000000000), none⟩
theorem row94_ok : row94.check := by decide +kernel
def row95 : ArcTable 16 := ⟨95/16, some (11979341/250000000), some (230971987/1000000000), none⟩
theorem row95_ok : row95.check := by decide +kernel
end Sharp.Step16.PeriodArcs

module
public import integration.PeriodArcTable
@[expose] public section
namespace Sharp.Seventeen.PeriodArcs
open Sharp.HighFrequency
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def row80 : ArcTable 17 := ⟨5, some (4272871/200000000), some (5496009/50000000), none⟩
theorem row80_ok : row80.check := by decide +kernel
def row81 : ArcTable 17 := ⟨81/16, some (4449947/200000000), some (115320061/1000000000), none⟩
theorem row81_ok : row81.check := by decide +kernel
def row82 : ArcTable 17 := ⟨41/8, some (11587049/500000000), some (120898039/1000000000), none⟩
theorem row82_ok : row82.check := by decide +kernel
def row83 : ArcTable 17 := ⟨83/16, some (4827479/200000000), some (126657367/1000000000), none⟩
theorem row83_ok : row83.check := by decide +kernel
def row84 : ArcTable 17 := ⟨21/4, some (12570413/500000000), some (132788589/1000000000), none⟩
theorem row84_ok : row84.check := by decide +kernel
def row85 : ArcTable 17 := ⟨85/16, some (13092807/500000000), some (69492801/500000000), none⟩
theorem row85_ok : row85.check := by decide +kernel
def row86 : ArcTable 17 := ⟨43/8, some (27273007/1000000000), some (14542763/100000000), none⟩
theorem row86_ok : row86.check := by decide +kernel
def row87 : ArcTable 17 := ⟨87/16, some (7101061/250000000), some (30425429/200000000), none⟩
theorem row87_ok : row87.check := by decide +kernel
def row88 : ArcTable 17 := ⟨11/2, some (14790283/500000000), some (31819799/200000000), none⟩
theorem row88_ok : row88.check := by decide +kernel
def row89 : ArcTable 17 := ⟨89/16, some (7701243/250000000), some (16636303/100000000), none⟩
theorem row89_ok : row89.check := by decide +kernel
def row90 : ArcTable 17 := ⟨45/8, some (32077287/1000000000), some (174136749/1000000000), none⟩
theorem row90_ok : row90.check := by decide +kernel
def row91 : ArcTable 17 := ⟨91/16, some (6679707/200000000), some (45526339/250000000), none⟩
theorem row91_ok : row91.check := by decide +kernel
def row92 : ArcTable 17 := ⟨23/4, some (8692481/250000000), some (190487593/1000000000), none⟩
theorem row92_ok : row92.check := by decide +kernel
def row93 : ArcTable 17 := ⟨93/16, some (4524083/125000000), some (99663367/500000000), none⟩
theorem row93_ok : row93.check := by decide +kernel
def row94 : ArcTable 17 := ⟨47/8, some (37667951/1000000000), some (208676049/1000000000), none⟩
theorem row94_ok : row94.check := by decide +kernel
def row95 : ArcTable 17 := ⟨95/16, some (7839397/200000000), some (218602109/1000000000), none⟩
theorem row95_ok : row95.check := by decide +kernel
end Sharp.Seventeen.PeriodArcs

module
public import integration.PeriodArcTable
@[expose] public section
namespace Sharp.Seventeen.PeriodArcs
open Sharp.HighFrequency
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def row16 : ArcTable 17 := ⟨1, some (237689/100000000), some (669881/250000000), some (399357/100000000)⟩
theorem row16_ok : row16.check := by decide +kernel
def row17 : ArcTable 17 := ⟨17/16, some (2450263/1000000000), some (1380261/500000000), some (4422729/1000000000)⟩
theorem row17_ok : row17.check := by decide +kernel
def row18 : ArcTable 17 := ⟨9/8, some (63147/25000000), some (711123/250000000), some (2471117/500000000)⟩
theorem row18_ok : row18.check := by decide +kernel
def row19 : ArcTable 17 := ⟨19/16, some (1301909/500000000), some (1465861/500000000), some (278317/50000000)⟩
theorem row19_ok : row19.check := by decide +kernel
def row20 : ArcTable 17 := ⟨5/4, some (1342079/500000000), some (1511281/500000000), some (6309737/1000000000)⟩
theorem row20_ok : row20.check := by decide +kernel
def row21 : ArcTable 17 := ⟨21/16, some (553397/200000000), some (1558721/500000000), some (112301/15625000)⟩
theorem row21_ok : row21.check := by decide +kernel
def row22 : ArcTable 17 := ⟨11/8, some (285239/100000000), some (3216861/1000000000), some (4106789/500000000)⟩
theorem row22_ok : row22.check := by decide +kernel
def row23 : ArcTable 17 := ⟨23/16, some (735117/250000000), some (1660713/500000000), some (940283/100000000)⟩
theorem row23_ok : row23.check := by decide +kernel
def row24 : ArcTable 17 := ⟨3/2, some (1515659/500000000), some (3431849/1000000000), some (10768327/1000000000)⟩
theorem row24_ok : row24.check := by decide +kernel
def row25 : ArcTable 17 := ⟨25/16, some (3125051/1000000000), some (3548991/1000000000), some (12322269/1000000000)⟩
theorem row25_ok : row25.check := by decide +kernel
def row26 : ArcTable 17 := ⟨13/8, some (322177/100000000), some (3673847/1000000000), some (3518869/250000000)⟩
theorem row26_ok : row26.check := by decide +kernel
def row27 : ArcTable 17 := ⟨27/16, some (3321601/1000000000), some (761513/200000000), some (3207417/200000000)⟩
theorem row27_ok : row27.check := by decide +kernel
def row28 : ArcTable 17 := ⟨7/4, some (342467/100000000), some (3951477/1000000000), some (18214467/1000000000)⟩
theorem row28_ok : row28.check := by decide +kernel
def row29 : ArcTable 17 := ⟨29/16, some (3531101/1000000000), some (4107107/1000000000), some (515327/25000000)⟩
theorem row29_ok : row29.check := by decide +kernel
def row30 : ArcTable 17 := ⟨15/8, some (910261/250000000), some (1069051/250000000), some (11618173/500000000)⟩
theorem row30_ok : row30.check := by decide +kernel
def row31 : ArcTable 17 := ⟨31/16, some (3754651/1000000000), some (4460763/1000000000), some (2608569/100000000)⟩
theorem row31_ok : row31.check := by decide +kernel
end Sharp.Seventeen.PeriodArcs

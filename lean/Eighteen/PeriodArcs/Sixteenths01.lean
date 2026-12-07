module
public import integration.PeriodArcTable
@[expose] public section
namespace Sharp.Eighteen.PeriodArcs
open Sharp.HighFrequency
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def row16 : ArcTable 18 := ⟨1, some (853877/500000000), some (968237/500000000), some (119071/40000000)⟩
theorem row16_ok : row16.check := by decide +kernel
def row17 : ArcTable 18 := ⟨17/16, some (1762659/1000000000), some (998593/500000000), some (1666801/500000000)⟩
theorem row17_ok : row17.check := by decide +kernel
def row18 : ArcTable 18 := ⟨9/8, some (909649/500000000), some (1030057/500000000), some (3772451/1000000000)⟩
theorem row18_ok : row18.check := by decide +kernel
def row19 : ArcTable 18 := ⟨19/16, some (469433/250000000), some (265683/125000000), some (1076907/250000000)⟩
theorem row19_ok : row19.check := by decide +kernel
def row20 : ArcTable 18 := ⟨5/4, some (242253/125000000), some (438697/200000000), some (990829/200000000)⟩
theorem row20_ok : row20.check := by decide +kernel
def row21 : ArcTable 18 := ⟨21/16, some (2000241/1000000000), some (226449/100000000), some (286371/50000000)⟩
theorem row21_ok : row21.check := by decide +kernel
def row22 : ArcTable 18 := ⟨11/8, some (516113/250000000), some (2338847/1000000000), some (1328589/200000000)⟩
theorem row22_ok : row22.check := by decide +kernel
def row23 : ArcTable 18 := ⟨23/16, some (2130729/1000000000), some (2417009/1000000000), some (7715931/1000000000)⟩
theorem row23_ok : row23.check := by decide +kernel
def row24 : ArcTable 18 := ⟨3/2, some (1099577/500000000), some (1249761/500000000), some (4480481/500000000)⟩
theorem row24_ok : row24.check := by decide +kernel
def row25 : ArcTable 18 := ⟨25/16, some (2269809/1000000000), some (517409/200000000), some (10391649/1000000000)⟩
theorem row25_ok : row25.check := by decide +kernel
def row26 : ArcTable 18 := ⟨13/8, some (2342777/1000000000), some (67009/25000000), some (12020331/1000000000)⟩
theorem row26_ok : row26.check := by decide +kernel
def row27 : ArcTable 18 := ⟨27/16, some (1209077/500000000), some (2780379/1000000000), some (13857741/1000000000)⟩
theorem row27_ok : row27.check := by decide +kernel
def row28 : ArcTable 18 := ⟨7/4, some (2496037/1000000000), some (1444089/500000000), some (15912847/1000000000)⟩
theorem row28_ok : row28.check := by decide +kernel
def row29 : ArcTable 18 := ⟨29/16, some (103061/40000000), some (3005009/1000000000), some (18192637/1000000000)⟩
theorem row29_ok : row29.check := by decide +kernel
def row30 : ArcTable 18 := ⟨15/8, some (664933/250000000), some (3132323/1000000000), some (5175497/250000000)⟩
theorem row30_ok : row30.check := by decide +kernel
def row31 : ArcTable 18 := ⟨31/16, some (2745777/1000000000), some (3271797/1000000000), some (23443649/1000000000)⟩
theorem row31_ok : row31.check := by decide +kernel
end Sharp.Eighteen.PeriodArcs

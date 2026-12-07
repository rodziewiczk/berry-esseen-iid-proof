module
public import integration.PeriodArcTable
@[expose] public section
namespace Sharp.Step15.PeriodArcs
open Sharp.HighFrequency
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def row16 : ArcTable 15 := ⟨1, some (1153087/250000000), some (51401/10000000), some (905367/125000000)⟩
theorem row16_ok : row16.check := by decide +kernel
def row17 : ArcTable 15 := ⟨17/16, some (4743001/1000000000), some (1056891/200000000), some (1966611/250000000)⟩
theorem row17_ok : row17.check := by decide +kernel
def row18 : ArcTable 15 := ⟨9/8, some (1219349/250000000), some (1358561/250000000), some (4299133/500000000)⟩
theorem row18_ok : row18.check := by decide +kernel
def row19 : ArcTable 15 := ⟨19/16, some (5015663/1000000000), some (698753/125000000), some (945199/100000000)⟩
theorem row19_ok : row19.check := by decide +kernel
def row20 : ArcTable 15 := ⟨5/4, some (1031587/200000000), some (359529/62500000), some (5220543/500000000)⟩
theorem row20_ok : row20.check := by decide +kernel
def row21 : ArcTable 15 := ⟨21/16, some (5304353/1000000000), some (2961179/500000000), some (11578667/1000000000)⟩
theorem row21_ok : row21.check := by decide +kernel
def row22 : ArcTable 15 := ⟨11/8, some (681883/125000000), some (610059/100000000), some (12877207/1000000000)⟩
theorem row22_ok : row22.check := by decide +kernel
def row23 : ArcTable 15 := ⟨23/16, some (5610221/1000000000), some (1572051/250000000), some (1434829/100000000)⟩
theorem row23_ok : row23.check := by decide +kernel
def row24 : ArcTable 15 := ⟨3/2, some (5769997/1000000000), some (1621599/250000000), some (4000587/250000000)⟩
theorem row24_ok : row24.check := by decide +kernel
def row25 : ArcTable 15 := ⟨25/16, some (593457/100000000), some (6696571/1000000000), some (4462129/250000000)⟩
theorem row25_ok : row25.check := by decide +kernel
def row26 : ArcTable 15 := ⟨13/8, some (6104111/1000000000), some (692031/100000000), some (4973621/250000000)⟩
theorem row26_ok : row26.check := by decide +kernel
def row27 : ArcTable 15 := ⟨27/16, some (3139413/500000000), some (1431867/200000000), some (2214613/100000000)⟩
theorem row27_ok : row27.check := by decide +kernel
def row28 : ArcTable 15 := ⟨7/4, some (161473/25000000), some (3707807/500000000), some (24607713/1000000000)⟩
theorem row28_ok : row28.check := by decide +kernel
def row29 : ArcTable 15 := ⟨29/16, some (6644593/1000000000), some (7691333/1000000000), some (109127/4000000)⟩
theorem row29_ok : row29.check := by decide +kernel
def row30 : ArcTable 15 := ⟨15/8, some (6836093/1000000000), some (7988941/1000000000), some (30169011/1000000000)⟩
theorem row30_ok : row30.check := by decide +kernel
def row31 : ArcTable 15 := ⟨31/16, some (1406733/200000000), some (8311171/1000000000), some (33268541/1000000000)⟩
theorem row31_ok : row31.check := by decide +kernel
end Sharp.Step15.PeriodArcs

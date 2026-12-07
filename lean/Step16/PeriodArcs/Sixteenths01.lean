module
public import integration.PeriodArcTable
@[expose] public section
namespace Sharp.Step16.PeriodArcs
open Sharp.HighFrequency
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def row16 : ArcTable 16 := ⟨1, some (1655033/500000000), some (1854969/500000000), some (5371459/1000000000)⟩
theorem row16_ok : row16.check := by decide +kernel
def row17 : ArcTable 16 := ⟨17/16, some (3408027/1000000000), some (1909019/500000000), some (5888341/1000000000)⟩
theorem row17_ok : row17.check := by decide +kernel
def row18 : ArcTable 16 := ⟨9/8, some (438611/125000000), some (122817/31250000), some (3252177/500000000)⟩
theorem row18_ok : row18.check := by decide +kernel
def row19 : ArcTable 16 := ⟨19/16, some (3612747/1000000000), some (2023331/500000000), some (1808379/250000000)⟩
theorem row19_ok : row19.check := by decide +kernel
def row20 : ArcTable 16 := ⟨5/4, some (371971/100000000), some (1042019/250000000), some (2022503/250000000)⟩
theorem row20_ok : row20.check := by decide +kernel
def row21 : ArcTable 16 := ⟨21/16, some (1914943/500000000), some (4294973/1000000000), some (1817583/200000000)⟩
theorem row21_ok : row21.check := by decide +kernel
def row22 : ArcTable 16 := ⟨11/8, some (3943391/1000000000), some (4428023/1000000000), some (10240877/1000000000)⟩
theorem row22_ok : row22.check := by decide +kernel
def row23 : ArcTable 16 := ⟨23/16, some (2030173/500000000), some (182721/40000000), some (1445229/125000000)⟩
theorem row23_ok : row23.check := by decide +kernel
def row24 : ArcTable 16 := ⟨3/2, some (2090441/500000000), some (4715911/1000000000), some (816419/62500000)⟩
theorem row24_ok : row24.check := by decide +kernel
def row25 : ArcTable 16 := ⟨25/16, some (4305137/1000000000), some (2436391/500000000), some (14754191/1000000000)⟩
theorem row25_ok : row25.check := by decide +kernel
def row26 : ArcTable 16 := ⟨13/8, some (4433247/1000000000), some (5039903/1000000000), some (8322777/500000000)⟩
theorem row26_ok : row26.check := by decide +kernel
def row27 : ArcTable 16 := ⟨27/16, some (2282687/500000000), some (1304673/250000000), some (1874431/100000000)⟩
theorem row27_ok : row27.check := by decide +kernel
def row28 : ArcTable 16 := ⟨7/4, some (4701677/1000000000), some (5410779/1000000000), some (21056263/1000000000)⟩
theorem row28_ok : row28.check := by decide +kernel
def row29 : ArcTable 16 := ⟨29/16, some (4842319/1000000000), some (5618003/1000000000), some (23585361/1000000000)⟩
theorem row29_ok : row29.check := by decide +kernel
def row30 : ArcTable 16 := ⟨15/8, some (997497/200000000), some (5842443/1000000000), some (1316683/50000000)⟩
theorem row30_ok : row30.check := by decide +kernel
def row31 : ArcTable 16 := ⟨31/16, some (41099/8000000), some (6086449/1000000000), some (29301347/1000000000)⟩
theorem row31_ok : row31.check := by decide +kernel
end Sharp.Step16.PeriodArcs

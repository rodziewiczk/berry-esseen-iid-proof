module
public import integration.PeriodArcTable
@[expose] public section
namespace Sharp.Seventeen.PeriodArcs
open Sharp.HighFrequency
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def row48 : ArcTable 17 := ⟨3, some (6446881/1000000000), some (13034759/1000000000), some (134130143/1000000000)⟩
theorem row48_ok : row48.check := by decide +kernel
def row49 : ArcTable 17 := ⟨49/16, some (666613/100000000), some (564021/40000000), some (76607547/500000000)⟩
theorem row49_ok : row49.check := by decide +kernel
def row50 : ArcTable 17 := ⟨25/8, some (689451/100000000), some (3815063/250000000), some (90318359/500000000)⟩
theorem row50_ok : row50.check := by decide +kernel
def row51 : ArcTable 17 := ⟨51/16, some (356623/50000000), some (3303723/200000000), some (45530289/200000000)⟩
theorem row51_ok : row51.check := by decide +kernel
def row52 : ArcTable 17 := ⟨13/4, some (2883/390625), some (4470109/250000000), some (346286681/1000000000)⟩
theorem row52_ok : row52.check := by decide +kernel
def row53 : ArcTable 17 := ⟨53/16, some (190979/25000000), some (4837613/250000000), some (408412387/100000000)⟩
theorem row53_ok : row53.check := by decide +kernel
def row54 : ArcTable 17 := ⟨27/8, some (3954591/500000000), some (10466607/500000000), none⟩
theorem row54_ok : row54.check := by decide +kernel
def row55 : ArcTable 17 := ⟨55/16, some (8190957/1000000000), some (4526613/200000000), none⟩
theorem row55_ok : row55.check := by decide +kernel
def row56 : ArcTable 17 := ⟨7/2, some (8485089/1000000000), some (12227051/500000000), none⟩
theorem row56_ok : row56.check := by decide +kernel
def row57 : ArcTable 17 := ⟨57/16, some (4396103/500000000), some (13200071/500000000), none⟩
theorem row57_ok : row57.check := by decide +kernel
def row58 : ArcTable 17 := ⟨29/8, some (9113121/1000000000), some (7118901/250000000), none⟩
theorem row58_ok : row58.check := by decide +kernel
def row59 : ArcTable 17 := ⟨59/16, some (9448609/1000000000), some (30683217/1000000000), none⟩
theorem row59_ok : row59.check := by decide +kernel
def row60 : ArcTable 17 := ⟨15/4, some (9799191/1000000000), some (8256421/250000000), none⟩
theorem row60_ok : row60.check := by decide +kernel
def row61 : ArcTable 17 := ⟨61/16, some (10165609/1000000000), some (8876393/250000000), none⟩
theorem row61_ok : row61.check := by decide +kernel
def row62 : ArcTable 17 := ⟨31/8, some (1318579/125000000), some (38125101/1000000000), none⟩
theorem row62_ok : row62.check := by decide +kernel
def row63 : ArcTable 17 := ⟨63/16, some (5474581/500000000), some (20443053/500000000), none⟩
theorem row63_ok : row63.check := by decide +kernel
end Sharp.Seventeen.PeriodArcs

module
public import integration.PeriodArcTable
@[expose] public section
namespace Sharp.Step16.PeriodArcs
open Sharp.HighFrequency
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def row48 : ArcTable 16 := ⟨3, some (8658901/1000000000), some (16563003/1000000000), some (34786079/250000000)⟩
theorem row48_ok : row48.check := by decide +kernel
def row49 : ArcTable 16 := ⟨49/16, some (2235771/250000000), some (17799591/1000000000), some (79172113/500000000)⟩
theorem row49_ok : row49.check := by decide +kernel
def row50 : ArcTable 16 := ⟨25/8, some (9238653/1000000000), some (19136123/1000000000), some (185873403/1000000000)⟩
theorem row50_ok : row50.check := by decide +kernel
def row51 : ArcTable 16 := ⟨51/16, some (9546119/1000000000), some (20576759/1000000000), some (58254783/250000000)⟩
theorem row51_ok : row51.check := by decide +kernel
def row52 : ArcTable 16 := ⟨13/4, some (9866059/1000000000), some (5531469/250000000), some (35179733/100000000)⟩
theorem row52_ok : row52.check := by decide +kernel
def row53 : ArcTable 16 := ⟨53/16, some (1019917/100000000), some (23787753/1000000000), some (408977137/100000000)⟩
theorem row53_ok : row53.check := by decide +kernel
def row54 : ArcTable 16 := ⟨27/8, some (10546263/1000000000), some (25566469/1000000000), none⟩
theorem row54_ok : row54.check := by decide +kernel
def row55 : ArcTable 16 := ⟨55/16, some (10907761/1000000000), some (6866461/250000000), none⟩
theorem row55_ok : row55.check := by decide +kernel
def row56 : ArcTable 16 := ⟨7/2, some (88159/7812500), some (29489427/1000000000), none⟩
theorem row56_ok : row56.check := by decide +kernel
def row57 : ArcTable 16 := ⟨57/16, some (1459593/125000000), some (7910127/250000000), none⟩
theorem row57_ok : row57.check := by decide +kernel
def row58 : ArcTable 16 := ⟨29/8, some (1208587/100000000), some (33923183/1000000000), none⟩
theorem row58_ok : row58.check := by decide +kernel
def row59 : ArcTable 16 := ⟨59/16, some (12512627/1000000000), some (36339461/1000000000), none⟩
theorem row59_ok : row59.check := by decide +kernel
def row60 : ArcTable 16 := ⟨15/4, some (6478767/500000000), some (19445693/500000000), none⟩
theorem row60_ok : row60.check := by decide +kernel
def row61 : ArcTable 16 := ⟨61/16, some (2684281/200000000), some (10395229/250000000), none⟩
theorem row61_ok : row61.check := by decide +kernel
def row62 : ArcTable 16 := ⟨31/8, some (13905083/1000000000), some (44409717/1000000000), none⟩
theorem row62_ok : row62.check := by decide +kernel
def row63 : ArcTable 16 := ⟨63/16, some (450299/31250000), some (47379081/1000000000), none⟩
theorem row63_ok : row63.check := by decide +kernel
end Sharp.Step16.PeriodArcs

module
public import integration.PeriodArcTable
@[expose] public section
namespace Sharp.Eighteen.PeriodArcs
open Sharp.HighFrequency
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def row48 : ArcTable 18 := ⟨3, some (2400651/500000000), some (10299879/1000000000), some (16244201/125000000)⟩
theorem row48_ok : row48.check := by decide +kernel
def row49 : ArcTable 18 := ⟨49/16, some (4970077/1000000000), some (11219687/1000000000), some (148936937/1000000000)⟩
theorem row49_ok : row49.check := by decide +kernel
def row50 : ArcTable 18 := ⟨25/8, some (2573059/500000000), some (2445501/200000000), some (22033041/125000000)⟩
theorem row50_ok : row50.check := by decide +kernel
def row51 : ArcTable 18 := ⟨51/16, some (5329803/1000000000), some (33321/2500000), some (55758707/250000000)⟩
theorem row51_ok : row51.check := by decide +kernel
def row52 : ArcTable 18 := ⟨13/4, some (1104311/200000000), some (14527557/1000000000), some (341695533/1000000000)⟩
theorem row52_ok : row52.check := by decide +kernel
def row53 : ArcTable 18 := ⟨53/16, some (5721867/1000000000), some (989381/62500000), some (2039705153/500000000)⟩
theorem row53_ok : row53.check := by decide +kernel
def row54 : ArcTable 18 := ⟨27/8, some (5931309/1000000000), some (17240999/1000000000), none⟩
theorem row54_ok : row54.check := by decide +kernel
def row55 : ArcTable 18 := ⟨55/16, some (6150261/1000000000), some (73301/3906250), none⟩
theorem row55_ok : row55.check := by decide +kernel
def row56 : ArcTable 18 := ⟨7/2, some (1275849/200000000), some (4081371/200000000), none⟩
theorem row56_ok : row56.check := by decide +kernel
def row57 : ArcTable 18 := ⟨57/16, some (6618813/1000000000), some (88683/4000000), none⟩
theorem row57_ok : row57.check := by decide +kernel
def row58 : ArcTable 18 := ⟨29/8, some (3434827/500000000), some (12030717/500000000), none⟩
theorem row58_ok : row58.check := by decide +kernel
def row59 : ArcTable 18 := ⟨59/16, some (7132443/1000000000), some (26082343/1000000000), none⟩
theorem row59_ok : row59.check := by decide +kernel
def row60 : ArcTable 18 := ⟨15/4, some (7407671/1000000000), some (5647357/200000000), none⟩
theorem row60_ok : row60.check := by decide +kernel
def row61 : ArcTable 18 := ⟨61/16, some (1924001/250000000), some (6105577/200000000), none⟩
theorem row61_ok : row61.check := by decide +kernel
def row62 : ArcTable 18 := ⟨31/8, some (7998133/1000000000), some (16479219/500000000), none⟩
theorem row62_ok : row62.check := by decide +kernel
def row63 : ArcTable 18 := ⟨63/16, some (415743/50000000), some (17765409/500000000), none⟩
theorem row63_ok : row63.check := by decide +kernel
end Sharp.Eighteen.PeriodArcs

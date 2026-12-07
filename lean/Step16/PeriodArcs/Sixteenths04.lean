module
public import integration.PeriodArcTable
@[expose] public section
namespace Sharp.Step16.PeriodArcs
open Sharp.HighFrequency
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def row64 : ArcTable 16 := ⟨4, some (7468111/500000000), some (50489947/1000000000), none⟩
theorem row64_ok : row64.check := by decide +kernel
def row65 : ArcTable 16 := ⟨65/16, some (15485439/1000000000), some (26871457/500000000), none⟩
theorem row65_ok : row65.check := by decide +kernel
def row66 : ArcTable 16 := ⟨33/8, some (16058167/1000000000), some (57138219/1000000000), none⟩
theorem row66_ok : row66.check := by decide +kernel
def row67 : ArcTable 16 := ⟨67/16, some (4163843/250000000), some (12135483/200000000), none⟩
theorem row67_ok : row67.check := by decide +kernel
def row68 : ArcTable 16 := ⟨17/4, some (8639019/500000000), some (64359597/1000000000), none⟩
theorem row68_ok : row68.check := by decide +kernel
def row69 : ArcTable 16 := ⟨69/16, some (8963873/500000000), some (68183127/1000000000), none⟩
theorem row69_ok : row69.check := by decide +kernel
def row70 : ArcTable 16 := ⟨35/8, some (2325681/125000000), some (72146913/1000000000), none⟩
theorem row70_ok : row70.check := by decide +kernel
def row71 : ArcTable 16 := ⟨71/16, some (19311803/1000000000), some (38124809/500000000), none⟩
theorem row71_ok : row71.check := by decide +kernel
def row72 : ArcTable 16 := ⟨9/2, some (2505987/125000000), some (16097917/200000000), none⟩
theorem row72_ok : row72.check := by decide +kernel
def row73 : ArcTable 16 := ⟨73/16, some (20814803/1000000000), some (84864893/1000000000), none⟩
theorem row73_ok : row73.check := by decide +kernel
def row74 : ArcTable 16 := ⟨37/8, some (21613637/1000000000), some (44686667/500000000), none⟩
theorem row74_ok : row74.check := by decide +kernel
def row75 : ArcTable 16 := ⟨75/16, some (11223097/500000000), some (2350313/25000000), none⟩
theorem row75_ok : row75.check := by decide +kernel
def row76 : ArcTable 16 := ⟨19/4, some (4662731/200000000), some (98779783/1000000000), none⟩
theorem row76_ok : row76.check := by decide +kernel
def row77 : ArcTable 16 := ⟨77/16, some (24216553/1000000000), some (103830283/1000000000), none⟩
theorem row77_ok : row77.check := by decide +kernel
def row78 : ArcTable 16 := ⟨39/8, some (12578021/500000000), some (54446477/500000000), none⟩
theorem row78_ok : row78.check := by decide +kernel
def row79 : ArcTable 16 := ⟨79/16, some (26133287/1000000000), some (57060869/500000000), none⟩
theorem row79_ok : row79.check := by decide +kernel
end Sharp.Step16.PeriodArcs

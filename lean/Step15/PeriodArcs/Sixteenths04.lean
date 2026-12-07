module
public import integration.PeriodArcTable
@[expose] public section
namespace Sharp.Step15.PeriodArcs
open Sharp.HighFrequency
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def row64 : ArcTable 15 := ⟨4, some (2450879/125000000), some (58637371/1000000000), none⟩
theorem row64_ok : row64.check := by decide +kernel
def row65 : ArcTable 15 := ⟨65/16, some (10145907/500000000), some (12423111/200000000), none⟩
theorem row65_ok : row65.check := by decide +kernel
def row66 : ArcTable 15 := ⟨33/8, some (10501943/500000000), some (32866459/500000000), none⟩
theorem row66_ok : row66.check := by decide +kernel
def row67 : ArcTable 15 := ⟨67/16, some (21744237/1000000000), some (69490987/1000000000), none⟩
theorem row67_ok : row67.check := by decide +kernel
def row68 : ArcTable 15 := ⟨17/4, some (22513899/1000000000), some (14677667/200000000), none⟩
theorem row68_ok : row68.check := by decide +kernel
def row69 : ArcTable 15 := ⟨69/16, some (11657311/500000000), some (38711301/500000000), none⟩
theorem row69_ok : row69.check := by decide +kernel
def row70 : ArcTable 15 := ⟨35/8, some (24147357/1000000000), some (8159239/100000000), none⟩
theorem row70_ok : row70.check := by decide +kernel
def row71 : ArcTable 15 := ⟨71/16, some (25012659/1000000000), some (10737001/125000000), none⟩
theorem row71_ok : row71.check := by decide +kernel
def row72 : ArcTable 15 := ⟨9/2, some (25911609/1000000000), some (90331529/1000000000), none⟩
theorem row72_ok : row72.check := by decide +kernel
def row73 : ArcTable 15 := ⟨73/16, some (13422647/500000000), some (94896787/1000000000), none⟩
theorem row73_ok : row73.check := by decide +kernel
def row74 : ArcTable 15 := ⟨37/8, some (27814809/1000000000), some (9958937/100000000), none⟩
theorem row74_ok : row74.check := by decide +kernel
def row75 : ArcTable 15 := ⟨75/16, some (720553/25000000), some (52203369/500000000), none⟩
theorem row75_ok : row75.check := by decide +kernel
def row76 : ArcTable 15 := ⟨19/4, some (5973677/200000000), some (6843519/62500000), none⟩
theorem row76_ok : row76.check := by decide +kernel
def row77 : ArcTable 15 := ⟨77/16, some (15476973/500000000), some (114592713/1000000000), none⟩
theorem row77_ok : row77.check := by decide +kernel
def row78 : ArcTable 15 := ⟨39/8, some (16039963/500000000), some (59926151/500000000), none⟩
theorem row78_ok : row78.check := by decide +kernel
def row79 : ArcTable 15 := ⟨79/16, some (1662371/50000000), some (15659031/125000000), none⟩
theorem row79_ok : row79.check := by decide +kernel
end Sharp.Step15.PeriodArcs

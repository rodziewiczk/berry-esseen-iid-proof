module
public import integration.PeriodArcTable
@[expose] public section
namespace Sharp.Eighteen.PeriodArcs
open Sharp.HighFrequency
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def row64 : ArcTable 18 := ⟨4, some (4323601/500000000), some (9561771/250000000), none⟩
theorem row64_ok : row64.check := by decide +kernel
def row65 : ArcTable 18 := ⟨65/16, some (179913/20000000), some (41108841/1000000000), none⟩
theorem row65_ok : row65.check := by decide +kernel
def row66 : ArcTable 18 := ⟨33/8, some (468051/50000000), some (352939/8000000), none⟩
theorem row66_ok : row66.check := by decide +kernel
def row67 : ArcTable 18 := ⟨67/16, some (4872077/500000000), some (11818617/250000000), none⟩
theorem row67_ok : row67.check := by decide +kernel
def row68 : ArcTable 18 := ⟨17/4, some (1014593/100000000), some (25290183/500000000), none⟩
theorem row68_ok : row68.check := by decide +kernel
def row69 : ArcTable 18 := ⟨69/16, some (5283787/500000000), some (5403463/100000000), none⟩
theorem row69_ok : row69.check := by decide +kernel
def row70 : ArcTable 18 := ⟨35/8, some (1100999/100000000), some (57636921/1000000000), none⟩
theorem row70_ok : row70.check := by decide +kernel
def row71 : ArcTable 18 := ⟨71/16, some (11473911/1000000000), some (61386619/1000000000), none⟩
theorem row71_ok : row71.check := by decide +kernel
def row72 : ArcTable 18 := ⟨9/2, some (11960321/1000000000), some (32641341/500000000), none⟩
theorem row72_ok : row72.check := by decide +kernel
def row73 : ArcTable 18 := ⟨73/16, some (3117561/250000000), some (69323759/1000000000), none⟩
theorem row73_ok : row73.check := by decide +kernel
def row74 : ArcTable 18 := ⟨37/8, some (162559/12500000), some (73508119/1000000000), none⟩
theorem row74_ok : row74.check := by decide +kernel
def row75 : ArcTable 18 := ⟨75/16, some (6782623/500000000), some (38916887/500000000), none⟩
theorem row75_ok : row75.check := by decide +kernel
def row76 : ArcTable 18 := ⟨19/4, some (1769119/125000000), some (20574597/250000000), none⟩
theorem row76_ok : row76.check := by decide +kernel
def row77 : ArcTable 18 := ⟨77/16, some (2953717/200000000), some (86900041/1000000000), none⟩
theorem row77_ok : row77.check := by decide +kernel
def row78 : ArcTable 18 := ⟨39/8, some (15413283/1000000000), some (91637467/1000000000), none⟩
theorem row78_ok : row78.check := by decide +kernel
def row79 : ArcTable 18 := ⟨79/16, some (16088217/1000000000), some (48342689/500000000), none⟩
theorem row79_ok : row79.check := by decide +kernel
end Sharp.Eighteen.PeriodArcs

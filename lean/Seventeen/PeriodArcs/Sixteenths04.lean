module
public import integration.PeriodArcTable
@[expose] public section
namespace Sharp.Seventeen.PeriodArcs
open Sharp.HighFrequency
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def row64 : ArcTable 17 := ⟨4, some (568419/50000000), some (10947523/250000000), none⟩
theorem row64_ok : row64.check := by decide +kernel
def row65 : ArcTable 17 := ⟨65/16, some (5903377/500000000), some (1463693/31250000), none⟩
theorem row65_ok : row65.check := by decide +kernel
def row66 : ArcTable 17 := ⟨33/8, some (12265163/1000000000), some (12507771/250000000), none⟩
theorem row66_ok : row66.check := by decide +kernel
def row67 : ArcTable 17 := ⟨67/16, some (509781/40000000), some (13342617/250000000), none⟩
theorem row67_ok : row67.check := by decide +kernel
def row68 : ArcTable 17 := ⟨17/4, some (6622887/500000000), some (14213997/250000000), none⟩
theorem row68_ok : row68.check := by decide +kernel
def row69 : ArcTable 17 := ⟨69/16, some (6885153/500000000), some (60486601/1000000000), none⟩
theorem row69_ok : row69.check := by decide +kernel
def row70 : ArcTable 17 := ⟨35/8, some (1431907/100000000), some (12852329/200000000), none⟩
theorem row70_ok : row70.check := by decide +kernel
def row71 : ArcTable 17 := ⟨71/16, some (14892773/1000000000), some (13636013/200000000), none⟩
theorem row71_ok : row71.check := by decide +kernel
def row72 : ArcTable 17 := ⟨9/2, some (1936557/125000000), some (3612027/50000000), none⟩
theorem row72_ok : row72.check := by decide +kernel
def row73 : ArcTable 17 := ⟨73/16, some (8059593/500000000), some (76441399/1000000000), none⟩
theorem row73_ok : row73.check := by decide +kernel
def row74 : ArcTable 17 := ⟨37/8, some (16774049/1000000000), some (16156139/200000000), none⟩
theorem row74_ok : row74.check := by decide +kernel
def row75 : ArcTable 17 := ⟨75/16, some (8729343/500000000), some (21314049/250000000), none⟩
theorem row75_ok : row75.check := by decide +kernel
def row76 : ArcTable 17 := ⟨19/4, some (18174267/1000000000), some (89865401/1000000000), none⟩
theorem row76_ok : row76.check := by decide +kernel
def row77 : ArcTable 17 := ⟨77/16, some (9460729/500000000), some (94606419/1000000000), none⟩
theorem row77_ok : row77.check := by decide +kernel
def row78 : ArcTable 17 := ⟨39/8, some (4925353/250000000), some (99644533/1000000000), none⟩
theorem row78_ok : row78.check := by decide +kernel
def row79 : ArcTable 17 := ⟨79/16, some (4103063/200000000), some (1308697/12500000), none⟩
theorem row79_ok : row79.check := by decide +kernel
end Sharp.Seventeen.PeriodArcs

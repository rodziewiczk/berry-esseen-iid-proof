module
public import integration.PeriodArcTable
@[expose] public section
namespace Sharp.Eighteen.PeriodArcs
open Sharp.HighFrequency
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def row80 : ArcTable 18 := ⟨5, some (8397283/500000000), some (20350123/200000000), none⟩
theorem row80_ok : row80.check := by decide +kernel
def row81 : ArcTable 18 := ⟨81/16, some (17533543/1000000000), some (106996327/1000000000), none⟩
theorem row81_ok : row81.check := by decide +kernel
def row82 : ArcTable 18 := ⟨41/8, some (1144219/62500000), some (112425389/1000000000), none⟩
theorem row82_ok : row82.check := by decide +kernel
def row83 : ArcTable 18 := ⟨83/16, some (19116679/1000000000), some (59020543/500000000), none⟩
theorem row83_ok : row83.check := by decide +kernel
def row84 : ArcTable 18 := ⟨21/4, some (3992457/200000000), some (15480937/125000000), none⟩
theorem row84_ok : row84.check := by decide +kernel
def row85 : ArcTable 18 := ⟨85/16, some (2605699/125000000), some (130049871/1000000000), none⟩
theorem row85_ok : row85.check := by decide +kernel
def row86 : ArcTable 18 := ⟨43/8, some (5441969/250000000), some (68164283/500000000), none⟩
theorem row86_ok : row86.check := by decide +kernel
def row87 : ArcTable 18 := ⟨87/16, some (4546083/200000000), some (17858731/125000000), none⟩
theorem row87_ok : row87.check := by decide +kernel
def row88 : ArcTable 18 := ⟨11/2, some (47469/2000000), some (149688649/1000000000), none⟩
theorem row88_ok : row88.check := by decide +kernel
def row89 : ArcTable 18 := ⟨89/16, some (12391433/500000000), some (3920113/25000000), none⟩
theorem row89_ok : row89.check := by decide +kernel
def row90 : ArcTable 18 := ⟨45/8, some (25875669/1000000000), some (164240457/1000000000), none⟩
theorem row90_ok : row90.check := by decide +kernel
def row91 : ArcTable 18 := ⟨91/16, some (13507019/500000000), some (172223267/1000000000), none⟩
theorem row91_ok : row91.check := by decide +kernel
def row92 : ArcTable 18 := ⟨23/4, some (881227/31250000), some (90218353/500000000), none⟩
theorem row92_ok : row92.check := by decide +kernel
def row93 : ArcTable 18 := ⟨93/16, some (29432641/1000000000), some (189112021/1000000000), none⟩
theorem row93_ok : row93.check := by decide +kernel
def row94 : ArcTable 18 := ⟨47/8, some (30715471/1000000000), some (198302687/1000000000), none⟩
theorem row94_ok : row94.check := by decide +kernel
def row95 : ArcTable 18 := ⟨95/16, some (32049019/1000000000), some (8323011/40000000), none⟩
theorem row95_ok : row95.check := by decide +kernel
end Sharp.Eighteen.PeriodArcs

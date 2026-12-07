module
public import integration.PeriodArcTable
@[expose] public section
namespace Sharp.Step15.PeriodArcs
open Sharp.HighFrequency
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def row80 : ArcTable 15 := ⟨5, some (34457579/1000000000), some (65427087/500000000), none⟩
theorem row80_ok : row80.check := by decide +kernel
def row81 : ArcTable 15 := ⟨81/16, some (17855749/500000000), some (136599999/1000000000), none⟩
theorem row81_ok : row81.check := by decide +kernel
def row82 : ArcTable 15 := ⟨41/8, some (37012481/1000000000), some (142682531/1000000000), none⟩
theorem row82_ok : row82.check := by decide +kernel
def row83 : ArcTable 15 := ⟨83/16, some (19179833/500000000), some (37203297/250000000), none⟩
theorem row83_ok : row83.check := by decide +kernel
def row84 : ArcTable 15 := ⟨21/4, some (39754091/1000000000), some (155158293/1000000000), none⟩
theorem row84_ok : row84.check := by decide +kernel
def row85 : ArcTable 15 := ⟨85/16, some (8239369/200000000), some (10107913/62500000), none⟩
theorem row85_ok : row85.check := by decide +kernel
def row86 : ArcTable 15 := ⟨43/8, some (42689003/1000000000), some (168528503/1000000000), none⟩
theorem row86_ok : row86.check := by decide +kernel
def row87 : ArcTable 15 := ⟨87/16, some (44231637/1000000000), some (87788113/500000000), none⟩
theorem row87_ok : row87.check := by decide +kernel
def row88 : ArcTable 15 := ⟨11/2, some (22912903/500000000), some (91533397/500000000), none⟩
theorem row88_ok : row88.check := by decide +kernel
def row89 : ArcTable 15 := ⟨89/16, some (593439/12500000), some (190701603/1000000000), none⟩
theorem row89_ok : row89.check := by decide +kernel
def row90 : ArcTable 15 := ⟨45/8, some (49178511/1000000000), some (7947187/40000000), none⟩
theorem row90_ok : row90.check := by decide +kernel
def row91 : ArcTable 15 := ⟨91/16, some (50936661/1000000000), some (207024667/1000000000), none⟩
theorem row91_ok : row91.check := by decide +kernel
def row92 : ArcTable 15 := ⟨23/4, some (2637527/50000000), some (215771891/1000000000), none⟩
theorem row92_ok : row92.check := by decide +kernel
def row93 : ArcTable 15 := ⟨93/16, some (13655273/250000000), some (224964303/1000000000), none⟩
theorem row93_ok : row93.check := by decide +kernel
def row94 : ArcTable 15 := ⟨47/8, some (28274637/500000000), some (117421489/500000000), none⟩
theorem row94_ok : row94.check := by decide +kernel
def row95 : ArcTable 15 := ⟨95/16, some (58535961/1000000000), some (122563173/500000000), none⟩
theorem row95_ok : row95.check := by decide +kernel
end Sharp.Step15.PeriodArcs

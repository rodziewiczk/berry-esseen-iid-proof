module
public import integration.PeriodArcTable
@[expose] public section
namespace Sharp.Step15.PeriodArcs
open Sharp.HighFrequency
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def row48 : ArcTable 15 := ⟨3, some (11631771/1000000000), some (21127637/1000000000), some (72617123/500000000)⟩
theorem row48_ok : row48.check := by decide +kernel
def row49 : ArcTable 15 := ⟨49/16, some (5999531/500000000), some (2256403/100000000), some (164565371/1000000000)⟩
theorem row49_ok : row49.check := by decide +kernel
def row50 : ArcTable 15 := ⟨25/8, some (6190217/500000000), some (3013279/125000000), some (192374571/1000000000)⟩
theorem row50_ok : row50.check := by decide +kernel
def row51 : ArcTable 15 := ⟨51/16, some (6388231/500000000), some (25757763/1000000000), some (119770899/500000000)⟩
theorem row51_ok : row51.check := by decide +kernel
def row52 : ArcTable 15 := ⟨13/4, some (13187803/1000000000), some (2752247/100000000), some (89620053/250000000)⟩
theorem row52_ok : row52.check := by decide +kernel
def row53 : ArcTable 15 := ⟨53/16, some (13615263/1000000000), some (7351029/250000000), some (2048304121/500000000)⟩
theorem row53_ok : row53.check := by decide +kernel
def row54 : ArcTable 15 := ⟨27/8, some (14059801/1000000000), some (31406217/1000000000), none⟩
theorem row54_ok : row54.check := by decide +kernel
def row55 : ArcTable 15 := ⟨55/16, some (7260917/500000000), some (6706407/200000000), none⟩
theorem row55_ok : row55.check := by decide +kernel
def row56 : ArcTable 15 := ⟨7/2, some (3750529/250000000), some (1431381/40000000), none⟩
theorem row56_ok : row56.check := by decide +kernel
def row57 : ArcTable 15 := ⟨57/16, some (3875357/250000000), some (19083187/500000000), none⟩
theorem row57_ok : row57.check := by decide +kernel
def row58 : ArcTable 15 := ⟨29/8, some (16020851/1000000000), some (20340733/500000000), none⟩
theorem row58_ok : row58.check := by decide +kernel
def row59 : ArcTable 15 := ⟨59/16, some (8280691/500000000), some (43330983/1000000000), none⟩
theorem row59_ok : row59.check := by decide +kernel
def row60 : ArcTable 15 := ⟨15/4, some (17123511/1000000000), some (4611621/100000000), none⟩
theorem row60_ok : row60.check := by decide +kernel
def row61 : ArcTable 15 := ⟨61/16, some (8854057/500000000), some (6129821/125000000), none⟩
theorem row61_ok : row61.check := by decide +kernel
def row62 : ArcTable 15 := ⟨31/8, some (18316101/1000000000), some (52099119/1000000000), none⟩
theorem row62_ok : row62.check := by decide +kernel
def row63 : ArcTable 15 := ⟨63/16, some (9474277/500000000), some (27649293/500000000), none⟩
theorem row63_ok : row63.check := by decide +kernel
end Sharp.Step15.PeriodArcs

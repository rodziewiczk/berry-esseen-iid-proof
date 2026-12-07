module

public import Step16.Cover.Strip258

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip258Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(43/140), (37/120)⟩, ⟨(1/8), (3/16)⟩, strip258From0.certified 0 (by decide +kernel)⟩

def strip258Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(43/140), (37/120)⟩, ⟨(-13/16), (-3/4)⟩, strip258From0.certified 1 (by decide +kernel)⟩

def strip258Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(43/140), (37/120)⟩, ⟨(-3/4), (-1/2)⟩, strip258From0.certified 2 (by decide +kernel)⟩

def strip258Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(43/140), (37/120)⟩, ⟨(-1/2), 0⟩, strip258From0.certified 3 (by decide +kernel)⟩

def strip258Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(43/140), (37/120)⟩, ⟨(-1/2), (-1/4)⟩, strip258From0.certified 4 (by decide +kernel)⟩

def strip258Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(43/140), (37/120)⟩, ⟨(-1/4), 0⟩, strip258From0.certified 5 (by decide +kernel)⟩

def strip258Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(43/140), (37/120)⟩, ⟨0, (1/8)⟩, strip258From0.certified 6 (by decide +kernel)⟩

def strip258Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(43/140), (37/120)⟩, ⟨0, (1/4)⟩, strip258From0.certified 7 (by decide +kernel)⟩

def strip258Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(43/140), (37/120)⟩, ⟨(1/4), (1/2)⟩, strip258From0.certified 8 (by decide +kernel)⟩

def strip258Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(43/140), (37/120)⟩, ⟨(-1/2), 0⟩, strip258From0.certified 9 (by decide +kernel)⟩

def strip258Box0 : CountCover :=
  ⟨⟨⟨(43/140), (37/120)⟩, ⟨(-81521/50000), (-3839/5000)⟩, (17459/100000), (44883/50000), (45527/100000), (70327/100000), (17459/100000), (12119/100000), (14876817729517907613527971633931150623076960129799385130453/12040347177322602234310489412328771381850163949920000000000), ⟨(4613091397/10000000000), (1183680077/2500000000)⟩, ⟨(-96494783557117/125000000000000), (-17709657873083/50000000000000)⟩⟩,
   [⟨⟨(43/140), (37/120)⟩, [strip258Cell0, strip258Cell1, strip258Cell2, strip258Cell3]⟩]⟩

theorem strip258Box0_checked : strip258Box0.check 16 = true := by decide +kernel

def strip258Box1 : CountCover :=
  ⟨⟨⟨(43/140), (37/120)⟩, ⟨(-76781/100000), (36433/100000)⟩, (20709/100000), (87727/100000), (23971/50000), (18067/25000), (20709/100000), (2913/20000), (67809803156639546933655109065986150880290118020868124997269/54944320145296177696467234110221969806083445439360000000000), ⟨(4613091397/10000000000), (4756122517/10000000000)⟩, ⟨(-365179842977777/1000000000000000), (173279811661861/1000000000000000)⟩⟩,
   [⟨⟨(43/140), (37/120)⟩, [strip258Cell4, strip258Cell5, strip258Cell6]⟩]⟩

theorem strip258Box1_checked : strip258Box1.check 16 = true := by decide +kernel

def strip258Box2 : CountCover :=
  ⟨⟨⟨(43/140), (37/120)⟩, ⟨(2277/6250), (66253/50000)⟩, (2767/20000), (2871/3125), (10423/25000), (13263/20000), (2767/20000), (9691/100000), (2519915749453657252528595967544705951938343194374277/2034215857460371143843743147502881015742880000000000), ⟨(4613091397/10000000000), (588842567/1250000000)⟩, ⟨(10504009110969/62500000000000), (39012586591451/62500000000000)⟩⟩,
   [⟨⟨(43/140), (37/120)⟩, [strip258Cell7, strip258Cell8, strip258Cell9]⟩]⟩

theorem strip258Box2_checked : strip258Box2.check 16 = true := by decide +kernel

def strip258Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip258Box0, strip258Box0_checked⟩,
   ⟨strip258Box1, strip258Box1_checked⟩,
   ⟨strip258Box2, strip258Box2_checked⟩]

end Sharp.Step16.CountPlacement

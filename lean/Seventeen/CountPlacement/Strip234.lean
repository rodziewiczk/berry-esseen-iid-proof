module

public import Seventeen.Cover.Strip234

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip234Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(39/140), (47/168)⟩, ⟨(-1/2), 0⟩, strip234From0.certified 0 (by decide +kernel)⟩

def strip234Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(39/140), (47/168)⟩, ⟨0, (1/8)⟩, strip234From0.certified 1 (by decide +kernel)⟩

def strip234Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(39/140), (47/168)⟩, ⟨(1/8), (3/16)⟩, strip234From0.certified 2 (by decide +kernel)⟩

def strip234Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(39/140), (47/168)⟩, ⟨(-13/16), (-3/4)⟩, strip234From0.certified 3 (by decide +kernel)⟩

def strip234Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(39/140), (47/168)⟩, ⟨(-3/4), (-1/2)⟩, strip234From0.certified 4 (by decide +kernel)⟩

def strip234Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(39/140), (47/168)⟩, ⟨(-3/4), (-1/2)⟩, strip234From0.certified 5 (by decide +kernel)⟩

def strip234Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(39/140), (47/168)⟩, ⟨(-1/2), (-1/4)⟩, strip234From0.certified 6 (by decide +kernel)⟩

def strip234Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(39/140), (47/168)⟩, ⟨(-1/4), 0⟩, strip234From0.certified 7 (by decide +kernel)⟩

def strip234Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(39/140), (47/168)⟩, ⟨(-1/2), 0⟩, strip234From0.certified 8 (by decide +kernel)⟩

def strip234Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(39/140), (47/168)⟩, ⟨0, (1/2)⟩, strip234From0.certified 9 (by decide +kernel)⟩

def strip234Box0 : CountCover :=
  ⟨⟨⟨(39/140), (47/168)⟩, ⟨(-16789/10000), (-38947/50000)⟩, (17431/100000), (45467/50000), (23477/50000), (73249/100000), (17431/100000), (2139/20000), (35191900707048577926345976308979785658820624417413581575639/26823565353813200089932732367454365213761636777414000000000), ⟨(2241480469/5000000000), (4601616139/10000000000)⟩, ⟨(-77256533357671/100000000000000), (-87298939826143/250000000000000)⟩⟩,
   [⟨⟨(39/140), (47/168)⟩, [strip234Cell0, strip234Cell1, strip234Cell2, strip234Cell3, strip234Cell4]⟩]⟩

theorem strip234Box0_checked : strip234Box0.check 17 = true := by decide +kernel

def strip234Box1 : CountCover :=
  ⟨⟨⟨(39/140), (47/168)⟩, ⟨(-15579/20000), (33959/100000)⟩, (10651/50000), (4439/5000), (24979/50000), (1877/2500), (10651/50000), (13251/100000), (5250963725110403749213056507056566018672785487672121000021719/4015014295570257445836904828110269949822636486774504000000000), ⟨(2241480469/5000000000), (1156572981/2500000000)⟩, ⟨(-18018250470999/50000000000000), (39276061861779/250000000000000)⟩⟩,
   [⟨⟨(39/140), (47/168)⟩, [strip234Cell5, strip234Cell6, strip234Cell7]⟩]⟩

theorem strip234Box1_checked : strip234Box1.check 17 = true := by decide +kernel

def strip234Box2 : CountCover :=
  ⟨⟨⟨(39/140), (47/168)⟩, ⟨(16979/50000), (142271/100000)⟩, (14991/100000), (92191/100000), (44341/100000), (70589/100000), (14991/100000), (1849/20000), (10402400209224099541159718897683107470430682738663/7906664808398332216229218099167864643464000000000), ⟨(2241480469/5000000000), (4585994077/10000000000)⟩, ⟨(38058096883151/250000000000000), (652453963328867/1000000000000000)⟩⟩,
   [⟨⟨(39/140), (47/168)⟩, [strip234Cell8, strip234Cell9]⟩]⟩

theorem strip234Box2_checked : strip234Box2.check 17 = true := by decide +kernel

def strip234Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip234Box0, strip234Box0_checked⟩,
   ⟨strip234Box1, strip234Box1_checked⟩,
   ⟨strip234Box2, strip234Box2_checked⟩]

end Sharp.Seventeen.CountPlacement

module

public import Step15.Cover.Strip329

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip329Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(47/120), (11/28)⟩, ⟨0, (1/2)⟩, strip329From0.certified 0 (by decide +kernel)⟩

def strip329Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(47/120), (11/28)⟩, ⟨(-1/2), 0⟩, strip329From0.certified 1 (by decide +kernel)⟩

def strip329Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(47/120), (587884069319243/1500000000000000)⟩, ⟨(1/4), (1/2)⟩, strip329From0.certified 2 (by decide +kernel)⟩

def strip329Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(47/120), (11/28)⟩, ⟨(-1/2), 0⟩, strip329From0.certified 3 (by decide +kernel)⟩

def strip329Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(47/120), (11/28)⟩, ⟨0, (1/4)⟩, strip329From0.certified 4 (by decide +kernel)⟩

def strip329Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(47/120), (11/28)⟩, ⟨0, (1/2)⟩, strip329From0.certified 5 (by decide +kernel)⟩

def strip329Box0 : CountCover :=
  ⟨⟨⟨(47/120), (11/28)⟩, ⟨(-61603/50000), (-15209/20000)⟩, (1177/20000), (47813/50000), (16581/50000), (2389/5000), (1177/20000), (709/12500), (8566334111/8000000000), ⟨(976245643/2000000000), (98477153/200000000)⟩, ⟨(-6066488056259/10000000000000), (-14847719984387/40000000000000)⟩⟩,
   [⟨⟨(47/120), (11/28)⟩, [strip329Cell0, strip329Cell1]⟩]⟩

theorem strip329Box0_checked : strip329Box0.check 15 = true := by decide +kernel

def strip329Box1 : CountCover :=
  ⟨⟨⟨(47/120), (11/28)⟩, ⟨(-38023/50000), (40899/100000)⟩, (3621/25000), (44839/50000), (42953/100000), (60049/100000), (3621/25000), (13963/100000), (8566334111/8000000000), ⟨(976245643/2000000000), (996346141/2000000000)⟩, ⟨(-37884069319243/100000000000000), (40749560820759/200000000000000)⟩⟩,
   [⟨⟨(47/120), (587884069319243/1500000000000000)⟩, [strip329Cell2, strip329Cell3, strip329Cell4]⟩,
    ⟨⟨(587884069319243/1500000000000000), (11/28)⟩, [strip329Cell3, strip329Cell4]⟩]⟩

theorem strip329Box1_checked : strip329Box1.check 15 = true := by decide +kernel

def strip329Box2 : CountCover :=
  ⟨⟨⟨(47/120), (11/28)⟩, ⟨(20449/50000), (11383/12500)⟩, (5519/100000), (19167/20000), (16101/50000), (47031/100000), (5519/100000), (5341/100000), (8566334111/8000000000), ⟨(976245643/2000000000), (2460689647/5000000000)⟩, ⟨(19963247153707/100000000000000), (28010030251801/62500000000000)⟩⟩,
   [⟨⟨(47/120), (11/28)⟩, [strip329Cell5]⟩]⟩

theorem strip329Box2_checked : strip329Box2.check 15 = true := by decide +kernel

def strip329Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip329Box0, strip329Box0_checked⟩,
   ⟨strip329Box1, strip329Box1_checked⟩,
   ⟨strip329Box2, strip329Box2_checked⟩]

end Sharp.Step15.CountPlacement

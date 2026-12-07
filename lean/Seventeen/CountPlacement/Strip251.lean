module

public import Seventeen.Cover.Strip251

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip251Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(251/840), (3/10)⟩, ⟨(1/4), (1/2)⟩, strip251From0.certified 0 (by decide +kernel)⟩

def strip251Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(251/840), (3/10)⟩, ⟨(-1/2), 0⟩, strip251From0.certified 1 (by decide +kernel)⟩

def strip251Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(251/840), (3/10)⟩, ⟨(-1/2), 0⟩, strip251From0.certified 2 (by decide +kernel)⟩

def strip251Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(251/840), (3/10)⟩, ⟨0, (1/8)⟩, strip251From0.certified 3 (by decide +kernel)⟩

def strip251Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(251/840), (3/10)⟩, ⟨(1/8), (3/16)⟩, strip251From0.certified 4 (by decide +kernel)⟩

def strip251Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(251/840), (3/10)⟩, ⟨(-13/16), (-3/4)⟩, strip251From0.certified 5 (by decide +kernel)⟩

def strip251Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(1016712826739133/3400000000000000), (3/10)⟩, ⟨(-3/4), (-1/2)⟩, strip251From0.certified 6 (by decide +kernel)⟩

def strip251Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(251/840), (3/10)⟩, ⟨0, (1/2)⟩, strip251From0.certified 7 (by decide +kernel)⟩

def strip251Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(251/840), (3/10)⟩, ⟨(-1/2), 0⟩, strip251From0.certified 8 (by decide +kernel)⟩

def strip251Box0 : CountCover :=
  ⟨⟨⟨(251/840), (3/10)⟩, ⟨(-163259/100000), (-75731/100000)⟩, (1951/12500), (22881/25000), (43163/100000), (68279/100000), (1951/12500), (2629/25000), (208035467846461247474205809534240922011634612857961/165259104431188495243914019097530207772200000000000), ⟨(4577361601/10000000000), (936335787/2000000000)⟩, ⟨(-152865244249833/200000000000000), (-346648171405331/1000000000000000)⟩⟩,
   [⟨⟨(251/840), (3/10)⟩, [strip251Cell0, strip251Cell1]⟩]⟩

theorem strip251Box0_checked : strip251Box0.check 17 = true := by decide +kernel

def strip251Box1 : CountCover :=
  ⟨⟨⟨(251/840), (3/10)⟩, ⟨(-18933/25000), (35401/100000)⟩, (18761/100000), (89767/100000), (22657/50000), (34891/50000), (18761/100000), (3159/25000), (28987595547083722208963662133347413324103849540167233614730073/23072687094741735984349595207250331193159233480186600000000000), ⟨(4577361601/10000000000), (940289067/2000000000)⟩, ⟨(-17802492905511/50000000000000), (33287173260867/200000000000000)⟩⟩,
   [⟨⟨(251/840), (1016712826739133/3400000000000000)⟩, [strip251Cell2, strip251Cell3, strip251Cell4, strip251Cell5]⟩,
    ⟨⟨(1016712826739133/3400000000000000), (3/10)⟩, [strip251Cell2, strip251Cell3, strip251Cell4, strip251Cell5, strip251Cell6]⟩]⟩

theorem strip251Box1_checked : strip251Box1.check 17 = true := by decide +kernel

def strip251Box2 : CountCover :=
  ⟨⟨⟨(251/840), (3/10)⟩, ⟨(177/500), (25161/20000)⟩, (11667/100000), (93593/100000), (39001/100000), (64249/100000), (11667/100000), (7967/100000), (98050498670402538124291983625697403199803692332421/77682022326883401084817696726310549335825000000000), ⟨(4577361601/10000000000), (4656854531/10000000000)⟩, ⟨(810193003377/5000000000000), (117171116854491/200000000000000)⟩⟩,
   [⟨⟨(251/840), (3/10)⟩, [strip251Cell7, strip251Cell8]⟩]⟩

theorem strip251Box2_checked : strip251Box2.check 17 = true := by decide +kernel

def strip251Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip251Box0, strip251Box0_checked⟩,
   ⟨strip251Box1, strip251Box1_checked⟩,
   ⟨strip251Box2, strip251Box2_checked⟩]

end Sharp.Seventeen.CountPlacement

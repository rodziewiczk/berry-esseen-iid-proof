module

public import Eighteen.Cover.Strip225

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip225Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(15/56), (113/420)⟩, ⟨0, (1/4)⟩, strip225From0.certified 0 (by decide +kernel)⟩

def strip225Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(15/56), (113/420)⟩, ⟨(1/4), (1/2)⟩, strip225From0.certified 1 (by decide +kernel)⟩

def strip225Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(1614169287237677/6000000000000000), (113/420)⟩, ⟨(-1/2), 0⟩, strip225From0.certified 2 (by decide +kernel)⟩

def strip225Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(15/56), (113/420)⟩, ⟨(-5/8), (-1/2)⟩, strip225From0.certified 3 (by decide +kernel)⟩

def strip225Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(15/56), (113/420)⟩, ⟨(-1/2), (-3/8)⟩, strip225From0.certified 4 (by decide +kernel)⟩

def strip225Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(15/56), (451/1680)⟩, ⟨(-3/8), (-5/16)⟩, strip225From0.certified 5 (by decide +kernel)⟩

def strip225Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(451/1680), (113/420)⟩, ⟨(-3/8), (-5/16)⟩, strip225From0.certified 6 (by decide +kernel)⟩

def strip225Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(15/56), (113/420)⟩, ⟨(-5/16), (-1/4)⟩, strip225From0.certified 7 (by decide +kernel)⟩

def strip225Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(15/56), (113/420)⟩, ⟨(-1/4), 0⟩, strip225From0.certified 8 (by decide +kernel)⟩

def strip225Box0 : CountCover :=
  ⟨⟨⟨(15/56), (113/420)⟩, ⟨(-1056/625), (-77343/100000)⟩, (14847/100000), (23213/25000), (44667/100000), (35659/50000), (14847/100000), (2183/25000), (368464277821974150649052444357721215708545137980063/272808994591513174580228940322221075374587500000000), ⟨(4428427417/10000000000), (1131672797/2500000000)⟩, ⟨(-37345202301/48828125000), (-342507861713031/1000000000000000)⟩⟩,
   [⟨⟨(15/56), (1614169287237677/6000000000000000)⟩, [strip225Cell0, strip225Cell1]⟩,
    ⟨⟨(1614169287237677/6000000000000000), (113/420)⟩, [strip225Cell0, strip225Cell1, strip225Cell2]⟩]⟩

theorem strip225Box0_checked : strip225Box0.check 18 = true := by decide +kernel

def strip225Box1 : CountCover :=
  ⟨⟨⟨(15/56), (113/420)⟩, ⟨(-2417/3125), (6281/20000)⟩, (25467/100000), (87551/100000), (53591/100000), (78273/100000), (25467/100000), (371/2500), (78215694319961563282929385322353226192067394747302434581661/58731797948969068660214892487665957163944151115875000000000), ⟨(4428427417/10000000000), (459139773/1000000000)⟩, ⟨(-1109740831341/3125000000000), (2883856914213/20000000000000)⟩⟩,
   [⟨⟨(15/56), (451/1680)⟩, [strip225Cell3, strip225Cell4, strip225Cell5, strip225Cell7, strip225Cell8]⟩,
    ⟨⟨(451/1680), (113/420)⟩, [strip225Cell3, strip225Cell4, strip225Cell6, strip225Cell7, strip225Cell8]⟩]⟩

theorem strip225Box1_checked : strip225Box1.check 18 = true := by decide +kernel

def strip225Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip225Box0, strip225Box0_checked⟩,
   ⟨strip225Box1, strip225Box1_checked⟩]

end Sharp.Eighteen.CountPlacement

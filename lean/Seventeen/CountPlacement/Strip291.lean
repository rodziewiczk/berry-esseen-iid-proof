module

public import Seventeen.Cover.Strip291

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip291Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(97/280), (73/210)⟩, ⟨0, (1/8)⟩, strip291From0.certified 0 (by decide +kernel)⟩

def strip291Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(97/280), (583/1680)⟩, ⟨(1/8), (3/16)⟩, strip291From0.certified 1 (by decide +kernel)⟩

def strip291Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(583/1680), (73/210)⟩, ⟨(1/8), (3/16)⟩, strip291From0.certified 2 (by decide +kernel)⟩

def strip291Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(97/280), (73/210)⟩, ⟨(-13/16), (-3/4)⟩, strip291From0.certified 3 (by decide +kernel)⟩

def strip291Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(97/280), (73/210)⟩, ⟨(-3/4), (-1/2)⟩, strip291From0.certified 4 (by decide +kernel)⟩

def strip291Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(97/280), (73/210)⟩, ⟨(-1/2), 0⟩, strip291From0.certified 5 (by decide +kernel)⟩

def strip291Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(97/280), (73/210)⟩, ⟨0, (1/4)⟩, strip291From0.certified 6 (by decide +kernel)⟩

def strip291Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(97/280), (73/210)⟩, ⟨(1/4), (1/2)⟩, strip291From0.certified 7 (by decide +kernel)⟩

def strip291Cell8 : CountRectangle :=
  ⟨8, 7, ⟨(368697569421911/1062500000000000), (73/210)⟩, ⟨(-1/2), 0⟩, strip291From0.certified 8 (by decide +kernel)⟩

def strip291Box0 : CountCover :=
  ⟨⟨⟨(97/280), (73/210)⟩, ⟨(-164907/100000), (123837/100000)⟩, (7331/50000), (3651/4000), (1251/3125), (30281/50000), (7331/50000), (11967/100000), (1204839759479/1050000000000), ⟨(47583171/100000000), (303240797/625000000)⟩, ⟨(-50006530110879/62500000000000), (37552430578089/62500000000000)⟩⟩,
   [⟨⟨(97/280), (368697569421911/1062500000000000)⟩, [strip291Cell0, strip291Cell1, strip291Cell3, strip291Cell4, strip291Cell5, strip291Cell6, strip291Cell7]⟩,
    ⟨⟨(368697569421911/1062500000000000), (583/1680)⟩, [strip291Cell0, strip291Cell1, strip291Cell3, strip291Cell4, strip291Cell5, strip291Cell6, strip291Cell7, strip291Cell8]⟩,
    ⟨⟨(583/1680), (73/210)⟩, [strip291Cell0, strip291Cell2, strip291Cell3, strip291Cell4, strip291Cell5, strip291Cell6, strip291Cell7, strip291Cell8]⟩]⟩

theorem strip291Box0_checked : strip291Box0.check 17 = true := by decide +kernel

def strip291Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip291Box0, strip291Box0_checked⟩]

end Sharp.Seventeen.CountPlacement

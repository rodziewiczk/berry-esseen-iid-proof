module

public import Step16.Cover.Strip291

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip291Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(97/280), (73/210)⟩, ⟨(-1/2), 0⟩, strip291From0.certified 0 (by decide +kernel)⟩

def strip291Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(97/280), (73/210)⟩, ⟨0, (1/4)⟩, strip291From0.certified 1 (by decide +kernel)⟩

def strip291Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(97/280), (621575367164109/1792000000000000)⟩, ⟨(5/32), (3/16)⟩, strip291From0.certified 2 (by decide +kernel)⟩

def strip291Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(621575367164109/1792000000000000), (44453623880587/128000000000000)⟩, ⟨(5/32), (3/16)⟩, strip291From0.certified 3 (by decide +kernel)⟩

def strip291Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(97/280), (73/210)⟩, ⟨(-13/16), (-3/4)⟩, strip291From0.certified 4 (by decide +kernel)⟩

def strip291Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(97/280), (73/210)⟩, ⟨(-3/4), (-1/2)⟩, strip291From0.certified 5 (by decide +kernel)⟩

def strip291Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(97/280), (73/210)⟩, ⟨(-1/2), 0⟩, strip291From0.certified 6 (by decide +kernel)⟩

def strip291Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(97/280), (73/210)⟩, ⟨(-1/2), 0⟩, strip291From0.certified 7 (by decide +kernel)⟩

def strip291Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(97/280), (73/210)⟩, ⟨0, (1/2)⟩, strip291From0.certified 8 (by decide +kernel)⟩

def strip291Box0 : CountCover :=
  ⟨⟨⟨(97/280), (73/210)⟩, ⟨(-74367/50000), (-9503/12500)⟩, (11453/100000), (23173/25000), (9429/25000), (58311/100000), (11453/100000), (4709/50000), (1204839759479/1050000000000), ⟨(47583171/100000000), (2418357761/5000000000)⟩, ⟨(-179846011612287/250000000000000), (-452182874013/1250000000000)⟩⟩,
   [⟨⟨(97/280), (73/210)⟩, [strip291Cell0, strip291Cell1]⟩]⟩

theorem strip291Box0_checked : strip291Box0.check 16 = true := by decide +kernel

def strip291Box1 : CountCover :=
  ⟨⟨⟨(97/280), (73/210)⟩, ⟨(-3041/4000), (36937/100000)⟩, (453/3125), (90769/100000), (3979/10000), (60837/100000), (453/3125), (2959/25000), (1204839759479/1050000000000), ⟨(47583171/100000000), (971267307/2000000000)⟩, ⟨(-2953623880587/8000000000000), (35875700518659/200000000000000)⟩⟩,
   [⟨⟨(97/280), (621575367164109/1792000000000000)⟩, [strip291Cell2, strip291Cell4, strip291Cell5, strip291Cell6]⟩,
    ⟨⟨(621575367164109/1792000000000000), (44453623880587/128000000000000)⟩, [strip291Cell3, strip291Cell4, strip291Cell5, strip291Cell6]⟩,
    ⟨⟨(44453623880587/128000000000000), (73/210)⟩, [strip291Cell4, strip291Cell5, strip291Cell6]⟩]⟩

theorem strip291Box1_checked : strip291Box1.check 16 = true := by decide +kernel

def strip291Box2 : CountCover :=
  ⟨⟨⟨(97/280), (73/210)⟩, ⟨(4617/12500), (108523/100000)⟩, (4461/50000), (9423/10000), (3497/10000), (55691/100000), (4461/50000), (7421/100000), (1204839759479/1050000000000), ⟨(47583171/100000000), (4820335003/10000000000)⟩, ⟨(219691500507/1250000000000), (523117215530569/1000000000000000)⟩⟩,
   [⟨⟨(97/280), (73/210)⟩, [strip291Cell7, strip291Cell8]⟩]⟩

theorem strip291Box2_checked : strip291Box2.check 16 = true := by decide +kernel

def strip291Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip291Box0, strip291Box0_checked⟩,
   ⟨strip291Box1, strip291Box1_checked⟩,
   ⟨strip291Box2, strip291Box2_checked⟩]

end Sharp.Step16.CountPlacement

module

public import Step15.Cover.Strip364

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip364Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(13/30), (73/168)⟩, ⟨0, (1/2)⟩, strip364From0.certified 0 (by decide +kernel)⟩

def strip364Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(13/30), (73/168)⟩, ⟨(-1/2), 0⟩, strip364From0.certified 1 (by decide +kernel)⟩

def strip364Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(13/30), (73/168)⟩, ⟨(-1/2), 0⟩, strip364From0.certified 2 (by decide +kernel)⟩

def strip364Box0 : CountCover :=
  ⟨⟨⟨(13/30), (73/168)⟩, ⟨(-24991/25000), (10427/25000)⟩, (201/4000), (48117/50000), (32271/100000), (163/400), (4691/100000), (201/4000), (861826241203/840000000000), ⟨(4955356249/10000000000), (4990619887/10000000000)⟩, ⟨(-124720581596017/250000000000000), (52037193561749/250000000000000)⟩⟩,
   [⟨⟨(13/30), (73/168)⟩, [strip364Cell0, strip364Cell1]⟩]⟩

theorem strip364Box0_checked : strip364Box0.check 15 = true := by decide +kernel

def strip364Box1 : CountCover :=
  ⟨⟨⟨(13/30), (73/168)⟩, ⟨(41707/100000), (73587/100000)⟩, (2737/100000), (97903/100000), (30329/100000), (763/2000), (643/25000), (2737/100000), (861826241203/840000000000), ⟨(4955356249/10000000000), (2487657207/5000000000)⟩, ⟨(206673043077043/1000000000000000), (183059230891509/500000000000000)⟩⟩,
   [⟨⟨(13/30), (73/168)⟩, [strip364Cell2]⟩]⟩

theorem strip364Box1_checked : strip364Box1.check 15 = true := by decide +kernel

def strip364Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip364Box0, strip364Box0_checked⟩,
   ⟨strip364Box1, strip364Box1_checked⟩]

end Sharp.Step15.CountPlacement

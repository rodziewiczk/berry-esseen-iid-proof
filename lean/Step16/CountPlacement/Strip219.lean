module

public import Step16.Cover.Strip219

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip219Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(73/280), (11/42)⟩, ⟨(-3/4), (-1/2)⟩, strip219From0.certified 0 (by decide +kernel)⟩

def strip219Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(73/280), (11/42)⟩, ⟨(-1/2), (-3/8)⟩, strip219From0.certified 1 (by decide +kernel)⟩

def strip219Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(73/280), (11/42)⟩, ⟨(-3/8), (-5/16)⟩, strip219From0.certified 2 (by decide +kernel)⟩

def strip219Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(73/280), (11/42)⟩, ⟨(-5/16), (-1/4)⟩, strip219From0.certified 3 (by decide +kernel)⟩

def strip219Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(73/280), (11/42)⟩, ⟨(-1/4), 0⟩, strip219From0.certified 4 (by decide +kernel)⟩

def strip219Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(73/280), (439/1680)⟩, ⟨(-11/16), (-5/8)⟩, strip219From0.certified 5 (by decide +kernel)⟩

def strip219Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(439/1680), (11/42)⟩, ⟨(-11/16), (-5/8)⟩, strip219From0.certified 6 (by decide +kernel)⟩

def strip219Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(73/280), (11/42)⟩, ⟨(-5/8), (-1/2)⟩, strip219From0.certified 7 (by decide +kernel)⟩

def strip219Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(73/280), (11/42)⟩, ⟨(-1/2), 0⟩, strip219From0.certified 8 (by decide +kernel)⟩

def strip219Box0 : CountCover :=
  ⟨⟨⟨(73/280), (11/42)⟩, ⟨(-87519/50000), (-40411/50000)⟩, (24437/100000), (86577/100000), (58521/100000), (21617/25000), (24437/100000), (14177/100000), (13505719155927339356072047997104464194734701858163/9997248117787448507966159796679596631102500000000), ⟨(1097560781/2500000000), (4567097357/10000000000)⟩, ⟨(-399707793587283/500000000000000), (-44353528720991/125000000000000)⟩⟩,
   [⟨⟨(73/280), (11/42)⟩, [strip219Cell0, strip219Cell1, strip219Cell2, strip219Cell3, strip219Cell4]⟩]⟩

theorem strip219Box0_checked : strip219Box0.check 16 = true := by decide +kernel

def strip219Box1 : CountCover :=
  ⟨⟨⟨(73/280), (11/42)⟩, ⟨(16869/50000), (148299/100000)⟩, (28193/100000), (84153/100000), (61547/100000), (11121/12500), (28193/100000), (16679/100000), (13255681779539234172807665126553542799929661164761/9861406145811488735975250553781951460292500000000), ⟨(1097560781/2500000000), (4592725581/10000000000)⟩, ⟨(18514752814689/125000000000000), (681096610936719/1000000000000000)⟩⟩,
   [⟨⟨(73/280), (439/1680)⟩, [strip219Cell5, strip219Cell7, strip219Cell8]⟩,
    ⟨⟨(439/1680), (11/42)⟩, [strip219Cell6, strip219Cell7, strip219Cell8]⟩]⟩

theorem strip219Box1_checked : strip219Box1.check 16 = true := by decide +kernel

def strip219Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip219Box0, strip219Box0_checked⟩,
   ⟨strip219Box1, strip219Box1_checked⟩]

end Sharp.Step16.CountPlacement

module

public import Step15.Cover.Strip330

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip330Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(11/28), (331/840)⟩, ⟨0, (1/2)⟩, strip330From0.certified 0 (by decide +kernel)⟩

def strip330Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(11/28), (331/840)⟩, ⟨(-1/2), 0⟩, strip330From0.certified 1 (by decide +kernel)⟩

def strip330Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(11/28), (331/840)⟩, ⟨(-1/2), 0⟩, strip330From0.certified 2 (by decide +kernel)⟩

def strip330Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(11/28), (331/840)⟩, ⟨0, (1/4)⟩, strip330From0.certified 3 (by decide +kernel)⟩

def strip330Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(11/28), (331/840)⟩, ⟨0, (1/2)⟩, strip330From0.certified 4 (by decide +kernel)⟩

def strip330Box0 : CountCover :=
  ⟨⟨⟨(11/28), (331/840)⟩, ⟨(-121611/100000), (-15209/20000)⟩, (1409/25000), (95791/100000), (4109/12500), (9469/20000), (1409/25000), (109/2000), (8981149495949/8400000000000), ⟨(2441927559/5000000000), (4924747977/10000000000)⟩, ⟨(-598903526230947/1000000000000000), (-37139276244831/100000000000000)⟩⟩,
   [⟨⟨(11/28), (331/840)⟩, [strip330Cell0, strip330Cell1]⟩]⟩

theorem strip330Box0_checked : strip330Box0.check 15 = true := by decide +kernel

def strip330Box1 : CountCover :=
  ⟨⟨⟨(11/28), (331/840)⟩, ⟨(-38023/50000), (40899/100000)⟩, (12723/100000), (45459/50000), (40757/100000), (7129/12500), (12723/100000), (3073/25000), (8981149495949/8400000000000), ⟨(2441927559/5000000000), (621560653/1250000000)⟩, ⟨(-23633600709019/62500000000000), (25421209147047/125000000000000)⟩⟩,
   [⟨⟨(11/28), (331/840)⟩, [strip330Cell2, strip330Cell3]⟩]⟩

theorem strip330Box1_checked : strip330Box1.check 15 = true := by decide +kernel

def strip330Box2 : CountCover :=
  ⟨⟨⟨(11/28), (331/840)⟩, ⟨(20449/50000), (4527/5000)⟩, (2713/50000), (47947/50000), (6431/20000), (46767/100000), (2713/50000), (527/10000), (8981149495949/8400000000000), ⟨(2441927559/5000000000), (4923326379/10000000000)⟩, ⟨(49934976653991/250000000000000), (22287898517733/50000000000000)⟩⟩,
   [⟨⟨(11/28), (331/840)⟩, [strip330Cell4]⟩]⟩

theorem strip330Box2_checked : strip330Box2.check 15 = true := by decide +kernel

def strip330Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip330Box0, strip330Box0_checked⟩,
   ⟨strip330Box1, strip330Box1_checked⟩,
   ⟨strip330Box2, strip330Box2_checked⟩]

end Sharp.Step15.CountPlacement

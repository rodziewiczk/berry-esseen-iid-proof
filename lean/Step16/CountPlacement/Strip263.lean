module

public import Step16.Cover.Strip263

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip263Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(263/840), (502036524793943/1600000000000000)⟩, ⟨(-7/8), (-3/4)⟩, strip263From0.certified 0 (by decide +kernel)⟩

def strip263Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(263/840), (11/35)⟩, ⟨(-3/4), (-1/2)⟩, strip263From0.certified 1 (by decide +kernel)⟩

def strip263Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(263/840), (11/35)⟩, ⟨(-1/2), 0⟩, strip263From0.certified 2 (by decide +kernel)⟩

def strip263Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(263/840), (11/35)⟩, ⟨(-1/2), (-1/4)⟩, strip263From0.certified 3 (by decide +kernel)⟩

def strip263Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(263/840), (11/35)⟩, ⟨(-1/4), 0⟩, strip263From0.certified 4 (by decide +kernel)⟩

def strip263Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(263/840), (11/35)⟩, ⟨0, (1/8)⟩, strip263From0.certified 5 (by decide +kernel)⟩

def strip263Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(263/840), (11/35)⟩, ⟨(1/8), (3/16)⟩, strip263From0.certified 6 (by decide +kernel)⟩

def strip263Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(5013579563800617/16000000000000000), (11/35)⟩, ⟨(-13/16), (-3/4)⟩, strip263From0.certified 7 (by decide +kernel)⟩

def strip263Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(263/840), (11/35)⟩, ⟨0, (1/2)⟩, strip263From0.certified 8 (by decide +kernel)⟩

def strip263Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(263/840), (11/35)⟩, ⟨(-1/2), 0⟩, strip263From0.certified 9 (by decide +kernel)⟩

def strip263Box0 : CountCover :=
  ⟨⟨⟨(263/840), (11/35)⟩, ⟨(-16203/10000), (-3839/5000)⟩, (8431/50000), (9/10), (11121/25000), (68753/100000), (8431/50000), (3007/25000), (10871021370865266182440005925230598794220765335817269040117/8892438573275807883884463890865408022565645921022265625000), ⟨(927505493/2000000000), (4754460581/10000000000)⟩, ⟨(-77036524793943/100000000000000), (-3560693587627/10000000000000)⟩⟩,
   [⟨⟨(263/840), (502036524793943/1600000000000000)⟩, [strip263Cell0, strip263Cell1, strip263Cell2]⟩,
    ⟨⟨(502036524793943/1600000000000000), (11/35)⟩, [strip263Cell1, strip263Cell2]⟩]⟩

theorem strip263Box0_checked : strip263Box0.check 16 = true := by decide +kernel

def strip263Box1 : CountCover :=
  ⟨⟨⟨(263/840), (11/35)⟩, ⟨(-76781/100000), (36433/100000)⟩, (4949/25000), (88151/100000), (46613/100000), (70527/100000), (4949/25000), (14283/100000), (59364975749729273861135175011442237024567513033960426204061/48592233520675984042388268515732071128860539836767968750000), ⟨(927505493/2000000000), (4773706151/10000000000)⟩, ⟨(-366529931979931/1000000000000000), (173920436199383/1000000000000000)⟩⟩,
   [⟨⟨(263/840), (5013579563800617/16000000000000000)⟩, [strip263Cell3, strip263Cell4, strip263Cell5, strip263Cell6]⟩,
    ⟨⟨(5013579563800617/16000000000000000), (11/35)⟩, [strip263Cell3, strip263Cell4, strip263Cell5, strip263Cell6, strip263Cell7]⟩]⟩

theorem strip263Box1_checked : strip263Box1.check 16 = true := by decide +kernel

def strip263Box2 : CountCover :=
  ⟨⟨⟨(263/840), (11/35)⟩, ⟨(2277/6250), (5089/4000)⟩, (6347/50000), (92427/100000), (10041/25000), (16063/25000), (6347/50000), (1143/12500), (2200533199175879119518480559492066836742365751349/1795949909565572169986504731113874263456250000000), ⟨(927505493/2000000000), (472698587/1000000000)⟩, ⟨(2111930007561/12500000000000), (2405563109243/4000000000000)⟩⟩,
   [⟨⟨(263/840), (11/35)⟩, [strip263Cell8, strip263Cell9]⟩]⟩

theorem strip263Box2_checked : strip263Box2.check 16 = true := by decide +kernel

def strip263Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip263Box0, strip263Box0_checked⟩,
   ⟨strip263Box1, strip263Box1_checked⟩,
   ⟨strip263Box2, strip263Box2_checked⟩]

end Sharp.Step16.CountPlacement

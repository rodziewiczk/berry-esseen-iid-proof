module

public import Step16.Cover.Strip221

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip221Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(221/840), (37/140)⟩, ⟨(-3/4), (-1/2)⟩, strip221From0.certified 0 (by decide +kernel)⟩

def strip221Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(221/840), (37/140)⟩, ⟨(-1/2), (-3/8)⟩, strip221From0.certified 1 (by decide +kernel)⟩

def strip221Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(221/840), (37/140)⟩, ⟨(-3/8), (-1/4)⟩, strip221From0.certified 2 (by decide +kernel)⟩

def strip221Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(221/840), (37/140)⟩, ⟨(-1/4), 0⟩, strip221From0.certified 3 (by decide +kernel)⟩

def strip221Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(221/840), (37/140)⟩, ⟨(-1/4), 0⟩, strip221From0.certified 4 (by decide +kernel)⟩

def strip221Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(221/840), (37/140)⟩, ⟨0, (1/8)⟩, strip221From0.certified 5 (by decide +kernel)⟩

def strip221Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(221/840), (37/140)⟩, ⟨(1/8), (3/16)⟩, strip221From0.certified 6 (by decide +kernel)⟩

def strip221Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(221/840), (443/1680)⟩, ⟨(-13/16), (-3/4)⟩, strip221From0.certified 7 (by decide +kernel)⟩

def strip221Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(443/1680), (37/140)⟩, ⟨(-13/16), (-3/4)⟩, strip221From0.certified 8 (by decide +kernel)⟩

def strip221Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(221/840), (37/140)⟩, ⟨(-3/4), (-1/2)⟩, strip221From0.certified 9 (by decide +kernel)⟩

def strip221Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(221/840), (17715538640827103/67200000000000000)⟩, ⟨(-21/32), (-5/8)⟩, strip221From0.certified 10 (by decide +kernel)⟩

def strip221Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(17715538640827103/67200000000000000), (422644697182243/1600000000000000)⟩, ⟨(-21/32), (-5/8)⟩, strip221From0.certified 11 (by decide +kernel)⟩

def strip221Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(221/840), (37/140)⟩, ⟨(-5/8), (-1/2)⟩, strip221From0.certified 12 (by decide +kernel)⟩

def strip221Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(221/840), (37/140)⟩, ⟨(-1/2), (-1/4)⟩, strip221From0.certified 13 (by decide +kernel)⟩

def strip221Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(221/840), (37/140)⟩, ⟨(-1/4), 0⟩, strip221From0.certified 14 (by decide +kernel)⟩

def strip221Box0 : CountCover :=
  ⟨⟨⟨(221/840), (37/140)⟩, ⟨(-87519/50000), (-40411/50000)⟩, (4647/20000), (21819/25000), (56723/100000), (2642/3125), (4647/20000), (13499/100000), (37783512933352965190199738005507363082629252543423/28078792725040429212676169072386839257887500000000), ⟨(880627353/2000000000), (1142805349/2500000000)⟩, ⟨(-100017181339131/125000000000000), (-35587031962083/100000000000000)⟩⟩,
   [⟨⟨(221/840), (37/140)⟩, [strip221Cell0, strip221Cell1, strip221Cell2, strip221Cell3]⟩]⟩

theorem strip221Box0_checked : strip221Box0.check 16 = true := by decide +kernel

def strip221Box1 : CountCover :=
  ⟨⟨⟨(221/840), (37/140)⟩, ⟨(-80823/100000), (33739/100000)⟩, (21121/100000), (4423/5000), (10157/20000), (4747/6250), (21121/100000), (3059/25000), (7153884962440022397410768440412182625489022631753474524157/5291728698200950575692109626619133344960198135030000000000), ⟨(880627353/2000000000), (4556746653/10000000000)⟩, ⟨(-368289934735419/1000000000000000), (153740075325567/1000000000000000)⟩⟩,
   [⟨⟨(221/840), (443/1680)⟩, [strip221Cell4, strip221Cell5, strip221Cell6, strip221Cell7, strip221Cell9]⟩,
    ⟨⟨(443/1680), (37/140)⟩, [strip221Cell4, strip221Cell5, strip221Cell6, strip221Cell8, strip221Cell9]⟩]⟩

theorem strip221Box1_checked : strip221Box1.check 16 = true := by decide +kernel

def strip221Box2 : CountCover :=
  ⟨⟨⟨(221/840), (37/140)⟩, ⟨(16869/50000), (148299/100000)⟩, (28811/100000), (83669/100000), (1551/2500), (89581/100000), (28811/100000), (4321/25000), (29408045660180868534517791732613012989764517065243/22012350569959297394380089104289748434450000000000), ⟨(880627353/2000000000), (144036959/312500000)⟩, ⟨(14855302817757/100000000000000), (21360536982741/31250000000000)⟩⟩,
   [⟨⟨(221/840), (17715538640827103/67200000000000000)⟩, [strip221Cell10, strip221Cell12, strip221Cell13, strip221Cell14]⟩,
    ⟨⟨(17715538640827103/67200000000000000), (422644697182243/1600000000000000)⟩, [strip221Cell11, strip221Cell12, strip221Cell13, strip221Cell14]⟩,
    ⟨⟨(422644697182243/1600000000000000), (37/140)⟩, [strip221Cell12, strip221Cell13, strip221Cell14]⟩]⟩

theorem strip221Box2_checked : strip221Box2.check 16 = true := by decide +kernel

def strip221Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip221Box0, strip221Box0_checked⟩,
   ⟨strip221Box1, strip221Box1_checked⟩,
   ⟨strip221Box2, strip221Box2_checked⟩]

end Sharp.Step16.CountPlacement

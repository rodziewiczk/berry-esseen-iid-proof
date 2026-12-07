module

public import Step16.Cover.Strip267

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip267Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(89/280), (67/210)⟩, ⟨(-3/4), (-1/2)⟩, strip267From0.certified 0 (by decide +kernel)⟩

def strip267Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(89/280), (67/210)⟩, ⟨(-1/2), 0⟩, strip267From0.certified 1 (by decide +kernel)⟩

def strip267Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(89/280), (67/210)⟩, ⟨(-1/2), (-1/4)⟩, strip267From0.certified 2 (by decide +kernel)⟩

def strip267Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(89/280), (67/210)⟩, ⟨(-1/4), 0⟩, strip267From0.certified 3 (by decide +kernel)⟩

def strip267Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(89/280), (107/336)⟩, ⟨0, (1/16)⟩, strip267From0.certified 4 (by decide +kernel)⟩

def strip267Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(107/336), (67/210)⟩, ⟨0, (1/16)⟩, strip267From0.certified 5 (by decide +kernel)⟩

def strip267Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(89/280), (107/336)⟩, ⟨(1/16), (1/8)⟩, strip267From0.certified 6 (by decide +kernel)⟩

def strip267Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(107/336), (67/210)⟩, ⟨(1/16), (1/8)⟩, strip267From0.certified 7 (by decide +kernel)⟩

def strip267Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(89/280), (107/336)⟩, ⟨(1/8), (3/16)⟩, strip267From0.certified 8 (by decide +kernel)⟩

def strip267Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(107/336), (67/210)⟩, ⟨(1/8), (3/16)⟩, strip267From0.certified 9 (by decide +kernel)⟩

def strip267Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(89/280), (107/336)⟩, ⟨(-13/16), (-3/4)⟩, strip267From0.certified 10 (by decide +kernel)⟩

def strip267Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(107/336), (67/210)⟩, ⟨(-13/16), (-3/4)⟩, strip267From0.certified 11 (by decide +kernel)⟩

def strip267Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(89/280), (67/210)⟩, ⟨(-3/4), (-1/2)⟩, strip267From0.certified 12 (by decide +kernel)⟩

def strip267Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(89/280), (67/210)⟩, ⟨0, (1/2)⟩, strip267From0.certified 13 (by decide +kernel)⟩

def strip267Cell14 : CountRectangle :=
  ⟨14, 6, ⟨(89/280), (67/210)⟩, ⟨(-1/2), 0⟩, strip267From0.certified 14 (by decide +kernel)⟩

def strip267Box0 : CountCover :=
  ⟨⟨⟨(89/280), (67/210)⟩, ⟨(-39881/25000), (-3839/5000)⟩, (8053/50000), (90357/100000), (21701/50000), (16803/25000), (8053/50000), (11717/100000), (16667702146453041260021191391615915520131708918050661853904799/13748172835513213931767529927407531044832401804479703750000000), ⟨(2328218093/5000000000), (476783479/1000000000)⟩, ⟨(-19014601925999/25000000000000), (-8938029259027/25000000000000)⟩⟩,
   [⟨⟨(89/280), (67/210)⟩, [strip267Cell0, strip267Cell1]⟩]⟩

theorem strip267Box0_checked : strip267Box0.check 16 = true := by decide +kernel

def strip267Box1 : CountCover :=
  ⟨⟨⟨(89/280), (67/210)⟩, ⟨(-76781/100000), (36433/100000)⟩, (9619/50000), (88399/100000), (45659/100000), (34653/50000), (9619/50000), (14077/100000), (37584386710163533126392993207975199137214954462849217111940379/31030355373943502170695257618221068258620520099805841250000000), ⟨(2328218093/5000000000), (4788318973/10000000000)⟩, ⟨(-367651919065913/1000000000000000), (174452825143309/1000000000000000)⟩⟩,
   [⟨⟨(89/280), (107/336)⟩, [strip267Cell2, strip267Cell3, strip267Cell4, strip267Cell6, strip267Cell8, strip267Cell10, strip267Cell12]⟩,
    ⟨⟨(107/336), (67/210)⟩, [strip267Cell2, strip267Cell3, strip267Cell5, strip267Cell7, strip267Cell9, strip267Cell11, strip267Cell12]⟩]⟩

theorem strip267Box1_checked : strip267Box1.check 16 = true := by decide +kernel

def strip267Box2 : CountCover :=
  ⟨⟨⟨(89/280), (67/210)⟩, ⟨(2277/6250), (61911/50000)⟩, (599/5000), (18553/20000), (4887/12500), (62801/100000), (599/5000), (8827/100000), (84924880763/70000000000), ⟨(2328218093/5000000000), (237035723/500000000)⟩, ⟨(5301352597761/31250000000000), (14675118646653/25000000000000)⟩⟩,
   [⟨⟨(89/280), (67/210)⟩, [strip267Cell13, strip267Cell14]⟩]⟩

theorem strip267Box2_checked : strip267Box2.check 16 = true := by decide +kernel

def strip267Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip267Box0, strip267Box0_checked⟩,
   ⟨strip267Box1, strip267Box1_checked⟩,
   ⟨strip267Box2, strip267Box2_checked⟩]

end Sharp.Step16.CountPlacement

module

public import Step15.Cover.Strip267

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip267Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(89/280), (596663117423153/1875000000000000)⟩, ⟨(-1/2), 0⟩, strip267From0.certified 0 (by decide +kernel)⟩

def strip267Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(89/280), (67/210)⟩, ⟨0, (1/8)⟩, strip267From0.certified 1 (by decide +kernel)⟩

def strip267Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(89/280), (107/336)⟩, ⟨(1/8), (3/16)⟩, strip267From0.certified 2 (by decide +kernel)⟩

def strip267Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(107/336), (67/210)⟩, ⟨(1/8), (3/16)⟩, strip267From0.certified 3 (by decide +kernel)⟩

def strip267Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(89/280), (67/210)⟩, ⟨(-13/16), (-3/4)⟩, strip267From0.certified 4 (by decide +kernel)⟩

def strip267Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(89/280), (67/210)⟩, ⟨(-3/4), (-1/2)⟩, strip267From0.certified 5 (by decide +kernel)⟩

def strip267Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(89/280), (797587488712473/2500000000000000)⟩, ⟨(-1/2), 0⟩, strip267From0.certified 6 (by decide +kernel)⟩

def strip267Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(89/280), (67/210)⟩, ⟨0, (1/16)⟩, strip267From0.certified 7 (by decide +kernel)⟩

def strip267Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(89/280), (107/336)⟩, ⟨(1/16), (1/8)⟩, strip267From0.certified 8 (by decide +kernel)⟩

def strip267Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(107/336), (67/210)⟩, ⟨(1/16), (1/8)⟩, strip267From0.certified 9 (by decide +kernel)⟩

def strip267Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(89/280), (107/336)⟩, ⟨(1/8), (5/32)⟩, strip267From0.certified 10 (by decide +kernel)⟩

def strip267Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(89/280), (1069/3360)⟩, ⟨(5/32), (3/16)⟩, strip267From0.certified 11 (by decide +kernel)⟩

def strip267Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(1069/3360), (107/336)⟩, ⟨(5/32), (3/16)⟩, strip267From0.certified 12 (by decide +kernel)⟩

def strip267Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(107/336), (67/210)⟩, ⟨(1/8), (5/32)⟩, strip267From0.certified 13 (by decide +kernel)⟩

def strip267Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(107/336), (51/160)⟩, ⟨(5/32), (3/16)⟩, strip267From0.certified 14 (by decide +kernel)⟩

def strip267Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(51/160), (67/210)⟩, ⟨(5/32), (3/16)⟩, strip267From0.certified 15 (by decide +kernel)⟩

def strip267Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(89/280), (107/336)⟩, ⟨(-13/16), (-3/4)⟩, strip267From16.certified 0 (by decide +kernel)⟩

def strip267Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(107/336), (67/210)⟩, ⟨(-13/16), (-3/4)⟩, strip267From16.certified 1 (by decide +kernel)⟩

def strip267Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(89/280), (67/210)⟩, ⟨(-3/4), (-1/2)⟩, strip267From16.certified 2 (by decide +kernel)⟩

def strip267Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(89/280), (67/210)⟩, ⟨(-5/8), (-1/2)⟩, strip267From16.certified 3 (by decide +kernel)⟩

def strip267Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(89/280), (67/210)⟩, ⟨(-1/2), (-3/8)⟩, strip267From16.certified 4 (by decide +kernel)⟩

def strip267Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(89/280), (67/210)⟩, ⟨(-3/8), (-5/16)⟩, strip267From16.certified 5 (by decide +kernel)⟩

def strip267Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(89/280), (107/336)⟩, ⟨(-5/16), (-1/4)⟩, strip267From16.certified 6 (by decide +kernel)⟩

def strip267Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(107/336), (67/210)⟩, ⟨(-5/16), (-1/4)⟩, strip267From16.certified 7 (by decide +kernel)⟩

def strip267Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(89/280), (67/210)⟩, ⟨(-1/4), 0⟩, strip267From16.certified 8 (by decide +kernel)⟩

def strip267Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(89/280), (67/210)⟩, ⟨(-1/2), 0⟩, strip267From16.certified 9 (by decide +kernel)⟩

def strip267Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(89/280), (67/210)⟩, ⟨0, (1/4)⟩, strip267From16.certified 10 (by decide +kernel)⟩

def strip267Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(89/280), (67/210)⟩, ⟨(1/4), (1/2)⟩, strip267From16.certified 11 (by decide +kernel)⟩

def strip267Box0 : CountCover :=
  ⟨⟨⟨(89/280), (67/210)⟩, ⟨(-40497/25000), (-3111/4000)⟩, (15959/100000), (89757/100000), (11261/25000), (6947/10000), (15959/100000), (12043/100000), (84924880763/70000000000), ⟨(2328218093/5000000000), (2386920449/5000000000)⟩, ⟨(-96663117423153/125000000000000), (-7243086487323/20000000000000)⟩⟩,
   [⟨⟨(89/280), (596663117423153/1875000000000000)⟩, [strip267Cell0, strip267Cell1, strip267Cell2, strip267Cell4, strip267Cell5]⟩,
    ⟨⟨(596663117423153/1875000000000000), (107/336)⟩, [strip267Cell1, strip267Cell2, strip267Cell4, strip267Cell5]⟩,
    ⟨⟨(107/336), (67/210)⟩, [strip267Cell1, strip267Cell3, strip267Cell4, strip267Cell5]⟩]⟩

theorem strip267Box0_checked : strip267Box0.check 15 = true := by decide +kernel

def strip267Box1 : CountCover :=
  ⟨⟨⟨(89/280), (67/210)⟩, ⟨(-82019/50000), (-3111/4000)⟩, (18087/100000), (88427/100000), (46807/100000), (71247/100000), (18087/100000), (6561/50000), (22674593034427832115314937549369639677899887384065765168455973/18739372843133231489862667633001743814421330058551157500000000), ⟨(2328218093/5000000000), (4788676601/10000000000)⟩, ⟨(-392762466137419/500000000000000), (-7243086487323/20000000000000)⟩⟩,
   [⟨⟨(89/280), (1069/3360)⟩, [strip267Cell6, strip267Cell7, strip267Cell8, strip267Cell10, strip267Cell11, strip267Cell16, strip267Cell18]⟩,
    ⟨⟨(1069/3360), (107/336)⟩, [strip267Cell6, strip267Cell7, strip267Cell8, strip267Cell10, strip267Cell12, strip267Cell16, strip267Cell18]⟩,
    ⟨⟨(107/336), (51/160)⟩, [strip267Cell6, strip267Cell7, strip267Cell9, strip267Cell13, strip267Cell14, strip267Cell17, strip267Cell18]⟩,
    ⟨⟨(51/160), (797587488712473/2500000000000000)⟩, [strip267Cell6, strip267Cell7, strip267Cell9, strip267Cell13, strip267Cell15, strip267Cell17, strip267Cell18]⟩,
    ⟨⟨(797587488712473/2500000000000000), (67/210)⟩, [strip267Cell7, strip267Cell9, strip267Cell13, strip267Cell15, strip267Cell17, strip267Cell18]⟩]⟩

theorem strip267Box1_checked : strip267Box1.check 15 = true := by decide +kernel

def strip267Box2 : CountCover :=
  ⟨⟨⟨(89/280), (67/210)⟩, ⟨(-4861/6250), (7949/20000)⟩, (22947/100000), (85207/100000), (1019/2000), (37643/50000), (22947/100000), (16901/100000), (15802634683838440146635633232165668447038305825441934933989894768356579/13075465344146044677362289786515135549209197806949490194643122500000000), ⟨(2328218093/5000000000), (1205596937/2500000000)⟩, ⟨(-5860406710757/15625000000000), (9583290052213/50000000000000)⟩⟩,
   [⟨⟨(89/280), (107/336)⟩, [strip267Cell19, strip267Cell20, strip267Cell21, strip267Cell22, strip267Cell24]⟩,
    ⟨⟨(107/336), (67/210)⟩, [strip267Cell19, strip267Cell20, strip267Cell21, strip267Cell23, strip267Cell24]⟩]⟩

theorem strip267Box2_checked : strip267Box2.check 15 = true := by decide +kernel

def strip267Box3 : CountCover :=
  ⟨⟨⟨(89/280), (67/210)⟩, ⟨(1242/3125), (72709/50000)⟩, (3467/20000), (88931/100000), (1438/3125), (17563/25000), (3467/20000), (393/3125), (1884942824849396965768287140446147288406771029133083316154631/1557235260608821846554586308903304795256653056244433750000000), ⟨(2328218093/5000000000), (2391719583/5000000000)⟩, ⟨(1445823435753/7812500000000), (173899539160347/250000000000000)⟩⟩,
   [⟨⟨(89/280), (67/210)⟩, [strip267Cell25, strip267Cell26, strip267Cell27]⟩]⟩

theorem strip267Box3_checked : strip267Box3.check 15 = true := by decide +kernel

def strip267Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip267Box0, strip267Box0_checked⟩,
   ⟨strip267Box1, strip267Box1_checked⟩,
   ⟨strip267Box2, strip267Box2_checked⟩,
   ⟨strip267Box3, strip267Box3_checked⟩]

end Sharp.Step15.CountPlacement

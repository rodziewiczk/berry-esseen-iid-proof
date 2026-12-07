module

public import Seventeen.Cover.Strip267

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip267Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(89/280), (67/210)⟩, ⟨(-1/2), (-3/8)⟩, strip267From0.certified 0 (by decide +kernel)⟩

def strip267Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(89/280), (107/336)⟩, ⟨(-3/8), (-5/16)⟩, strip267From0.certified 1 (by decide +kernel)⟩

def strip267Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(107/336), (67/210)⟩, ⟨(-3/8), (-5/16)⟩, strip267From0.certified 2 (by decide +kernel)⟩

def strip267Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(89/280), (107/336)⟩, ⟨(-5/16), (-9/32)⟩, strip267From0.certified 3 (by decide +kernel)⟩

def strip267Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(89/280), (107/336)⟩, ⟨(-9/32), (-1/4)⟩, strip267From0.certified 4 (by decide +kernel)⟩

def strip267Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(107/336), (67/210)⟩, ⟨(-5/16), (-9/32)⟩, strip267From0.certified 5 (by decide +kernel)⟩

def strip267Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(107/336), (67/210)⟩, ⟨(-9/32), (-1/4)⟩, strip267From0.certified 6 (by decide +kernel)⟩

def strip267Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(89/280), (67/210)⟩, ⟨(-1/4), (-3/16)⟩, strip267From0.certified 7 (by decide +kernel)⟩

def strip267Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(89/280), (67/210)⟩, ⟨(-3/16), (-1/8)⟩, strip267From0.certified 8 (by decide +kernel)⟩

def strip267Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(89/280), (67/210)⟩, ⟨(-1/8), 0⟩, strip267From0.certified 9 (by decide +kernel)⟩

def strip267Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(89/280), (107/336)⟩, ⟨0, (1/32)⟩, strip267From0.certified 10 (by decide +kernel)⟩

def strip267Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(89/280), (1069/3360)⟩, ⟨(1/32), (1/16)⟩, strip267From0.certified 11 (by decide +kernel)⟩

def strip267Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(1069/3360), (107/336)⟩, ⟨(1/32), (1/16)⟩, strip267From0.certified 12 (by decide +kernel)⟩

def strip267Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(107/336), (67/210)⟩, ⟨0, (1/32)⟩, strip267From0.certified 13 (by decide +kernel)⟩

def strip267Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(107/336), (51/160)⟩, ⟨(1/32), (1/16)⟩, strip267From0.certified 14 (by decide +kernel)⟩

def strip267Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(51/160), (67/210)⟩, ⟨(1/32), (1/16)⟩, strip267From0.certified 15 (by decide +kernel)⟩

def strip267Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(676622579855981/2125000000000000), (28446574176975601/89250000000000000)⟩, ⟨(1/16), (5/64)⟩, strip267From16.certified 0 (by decide +kernel)⟩

def strip267Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(28446574176975601/89250000000000000), (67/210)⟩, ⟨(1/16), (5/64)⟩, strip267From16.certified 1 (by decide +kernel)⟩

def strip267Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(89/280), (5421061891038361/17000000000000000)⟩, ⟨0, (1/16)⟩, strip267From16.certified 2 (by decide +kernel)⟩

def strip267Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(89/280), (107/336)⟩, ⟨(1/16), (1/8)⟩, strip267From16.certified 3 (by decide +kernel)⟩

def strip267Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(107/336), (67/210)⟩, ⟨(1/16), (1/8)⟩, strip267From16.certified 4 (by decide +kernel)⟩

def strip267Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(89/280), (1069/3360)⟩, ⟨(1/8), (5/32)⟩, strip267From16.certified 5 (by decide +kernel)⟩

def strip267Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(1069/3360), (107/336)⟩, ⟨(1/8), (5/32)⟩, strip267From16.certified 6 (by decide +kernel)⟩

def strip267Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(89/280), (1069/3360)⟩, ⟨(5/32), (3/16)⟩, strip267From16.certified 7 (by decide +kernel)⟩

def strip267Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(1069/3360), (107/336)⟩, ⟨(5/32), (3/16)⟩, strip267From16.certified 8 (by decide +kernel)⟩

def strip267Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(107/336), (51/160)⟩, ⟨(1/8), (5/32)⟩, strip267From16.certified 9 (by decide +kernel)⟩

def strip267Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(51/160), (67/210)⟩, ⟨(1/8), (5/32)⟩, strip267From16.certified 10 (by decide +kernel)⟩

def strip267Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(107/336), (51/160)⟩, ⟨(5/32), (3/16)⟩, strip267From16.certified 11 (by decide +kernel)⟩

def strip267Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(51/160), (67/210)⟩, ⟨(5/32), (3/16)⟩, strip267From16.certified 12 (by decide +kernel)⟩

def strip267Cell29 : CountRectangle :=
  ⟨29, 6, ⟨(89/280), (107/336)⟩, ⟨(-13/16), (-3/4)⟩, strip267From16.certified 13 (by decide +kernel)⟩

def strip267Cell30 : CountRectangle :=
  ⟨30, 6, ⟨(107/336), (67/210)⟩, ⟨(-13/16), (-3/4)⟩, strip267From16.certified 14 (by decide +kernel)⟩

def strip267Cell31 : CountRectangle :=
  ⟨31, 6, ⟨(89/280), (67/210)⟩, ⟨(-3/4), (-1/2)⟩, strip267From16.certified 15 (by decide +kernel)⟩

def strip267Cell32 : CountRectangle :=
  ⟨32, 6, ⟨(89/280), (67/210)⟩, ⟨(-1/2), 0⟩, strip267From32.certified 0 (by decide +kernel)⟩

def strip267Cell33 : CountRectangle :=
  ⟨33, 6, ⟨(89/280), (67/210)⟩, ⟨(-1/2), 0⟩, strip267From32.certified 1 (by decide +kernel)⟩

def strip267Cell34 : CountRectangle :=
  ⟨34, 6, ⟨(89/280), (67/210)⟩, ⟨0, (1/2)⟩, strip267From32.certified 2 (by decide +kernel)⟩

def strip267Box0 : CountCover :=
  ⟨⟨⟨(89/280), (67/210)⟩, ⟨(-186247/100000), (-18817/25000)⟩, (24249/100000), (10769/12500), (199/400), (36981/50000), (24249/100000), (17543/100000), (4278996960319325868139885086605597767033436912070912309305231/3546344967832454948566114991915497151679744024241918125000000), ⟨(2328218093/5000000000), (1202914049/2500000000)⟩, ⟨(-224039132884103/250000000000000), (-43810079855981/125000000000000)⟩⟩,
   [⟨⟨(89/280), (1069/3360)⟩, [strip267Cell0, strip267Cell1, strip267Cell3, strip267Cell4, strip267Cell7, strip267Cell8, strip267Cell9, strip267Cell10, strip267Cell11]⟩,
    ⟨⟨(1069/3360), (676622579855981/2125000000000000)⟩, [strip267Cell0, strip267Cell1, strip267Cell3, strip267Cell4, strip267Cell7, strip267Cell8, strip267Cell9, strip267Cell10, strip267Cell12]⟩,
    ⟨⟨(676622579855981/2125000000000000), (107/336)⟩, [strip267Cell0, strip267Cell1, strip267Cell3, strip267Cell4, strip267Cell7, strip267Cell8, strip267Cell9, strip267Cell10, strip267Cell12, strip267Cell16]⟩,
    ⟨⟨(107/336), (28446574176975601/89250000000000000)⟩, [strip267Cell0, strip267Cell2, strip267Cell5, strip267Cell6, strip267Cell7, strip267Cell8, strip267Cell9, strip267Cell13, strip267Cell14, strip267Cell16]⟩,
    ⟨⟨(28446574176975601/89250000000000000), (51/160)⟩, [strip267Cell0, strip267Cell2, strip267Cell5, strip267Cell6, strip267Cell7, strip267Cell8, strip267Cell9, strip267Cell13, strip267Cell14, strip267Cell17]⟩,
    ⟨⟨(51/160), (67/210)⟩, [strip267Cell0, strip267Cell2, strip267Cell5, strip267Cell6, strip267Cell7, strip267Cell8, strip267Cell9, strip267Cell13, strip267Cell15, strip267Cell17]⟩]⟩

theorem strip267Box0_checked : strip267Box0.check 17 = true := by decide +kernel

def strip267Box1 : CountCover :=
  ⟨⟨⟨(89/280), (67/210)⟩, ⟨(-75269/100000), (35709/100000)⟩, (16449/100000), (45341/50000), (41761/100000), (2603/4000), (16449/100000), (11969/100000), (7229937339052782911796571554607609947340512118027944479029639/5961739379612747776640723954606158021534067415927272500000000), ⟨(2328218093/5000000000), (4763739269/10000000000)⟩, ⟨(-358561891038361/1000000000000000), (170108365556721/1000000000000000)⟩⟩,
   [⟨⟨(89/280), (1069/3360)⟩, [strip267Cell18, strip267Cell19, strip267Cell21, strip267Cell23, strip267Cell29, strip267Cell31, strip267Cell32]⟩,
    ⟨⟨(1069/3360), (107/336)⟩, [strip267Cell18, strip267Cell19, strip267Cell22, strip267Cell24, strip267Cell29, strip267Cell31, strip267Cell32]⟩,
    ⟨⟨(107/336), (51/160)⟩, [strip267Cell18, strip267Cell20, strip267Cell25, strip267Cell27, strip267Cell30, strip267Cell31, strip267Cell32]⟩,
    ⟨⟨(51/160), (5421061891038361/17000000000000000)⟩, [strip267Cell18, strip267Cell20, strip267Cell26, strip267Cell28, strip267Cell30, strip267Cell31, strip267Cell32]⟩,
    ⟨⟨(5421061891038361/17000000000000000), (67/210)⟩, [strip267Cell20, strip267Cell26, strip267Cell28, strip267Cell30, strip267Cell31, strip267Cell32]⟩]⟩

theorem strip267Box1_checked : strip267Box1.check 17 = true := by decide +kernel

def strip267Box2 : CountCover :=
  ⟨⟨⟨(89/280), (67/210)⟩, ⟨(8927/25000), (69023/50000)⟩, (14439/100000), (18409/20000), (43103/100000), (33221/50000), (14439/100000), (2111/20000), (5844959457774833617475126623868554561711919587564631/4821648173607585585143212007121593296818027500000000), ⟨(2328218093/5000000000), (4751313137/10000000000)⟩, ⟨(20784002916211/125000000000000), (327949886655151/500000000000000)⟩⟩,
   [⟨⟨(89/280), (67/210)⟩, [strip267Cell33, strip267Cell34]⟩]⟩

theorem strip267Box2_checked : strip267Box2.check 17 = true := by decide +kernel

def strip267Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip267Box0, strip267Box0_checked⟩,
   ⟨strip267Box1, strip267Box1_checked⟩,
   ⟨strip267Box2, strip267Box2_checked⟩]

end Sharp.Seventeen.CountPlacement

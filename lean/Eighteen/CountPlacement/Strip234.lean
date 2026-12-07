module

public import Eighteen.Cover.Strip234

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip234Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(39/140), (67/240)⟩, ⟨(1/8), (3/16)⟩, strip234From0.certified 0 (by decide +kernel)⟩

def strip234Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(67/240), (47/168)⟩, ⟨(1/8), (3/16)⟩, strip234From0.certified 1 (by decide +kernel)⟩

def strip234Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(39/140), (937/3360)⟩, ⟨(3/16), (13/64)⟩, strip234From0.certified 2 (by decide +kernel)⟩

def strip234Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(39/140), (1873/6720)⟩, ⟨(13/64), (7/32)⟩, strip234From0.certified 3 (by decide +kernel)⟩

def strip234Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(1873/6720), (937/3360)⟩, ⟨(13/64), (7/32)⟩, strip234From0.certified 4 (by decide +kernel)⟩

def strip234Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(937/3360), (67/240)⟩, ⟨(3/16), (13/64)⟩, strip234From0.certified 5 (by decide +kernel)⟩

def strip234Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(937/3360), (125/448)⟩, ⟨(13/64), (7/32)⟩, strip234From0.certified 6 (by decide +kernel)⟩

def strip234Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(125/448), (67/240)⟩, ⟨(13/64), (7/32)⟩, strip234From0.certified 7 (by decide +kernel)⟩

def strip234Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(39/140), (937/3360)⟩, ⟨(-25/32), (-3/4)⟩, strip234From0.certified 8 (by decide +kernel)⟩

def strip234Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(937/3360), (67/240)⟩, ⟨(-25/32), (-3/4)⟩, strip234From0.certified 9 (by decide +kernel)⟩

def strip234Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(67/240), (313/1120)⟩, ⟨(3/16), (7/32)⟩, strip234From0.certified 10 (by decide +kernel)⟩

def strip234Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(313/1120), (47/168)⟩, ⟨(3/16), (7/32)⟩, strip234From0.certified 11 (by decide +kernel)⟩

def strip234Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(67/240), (313/1120)⟩, ⟨(-25/32), (-3/4)⟩, strip234From0.certified 12 (by decide +kernel)⟩

def strip234Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(313/1120), (47/168)⟩, ⟨(-25/32), (-3/4)⟩, strip234From0.certified 13 (by decide +kernel)⟩

def strip234Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(39/140), (67/240)⟩, ⟨(-3/4), (-11/16)⟩, strip234From0.certified 14 (by decide +kernel)⟩

def strip234Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(67/240), (47/168)⟩, ⟨(-3/4), (-11/16)⟩, strip234From0.certified 15 (by decide +kernel)⟩

def strip234Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(39/140), (47/168)⟩, ⟨(-11/16), (-5/8)⟩, strip234From16.certified 0 (by decide +kernel)⟩

def strip234Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(39/140), (47/168)⟩, ⟨(-5/8), (-1/2)⟩, strip234From16.certified 1 (by decide +kernel)⟩

def strip234Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(39/140), (47/168)⟩, ⟨(-1/2), (-3/8)⟩, strip234From16.certified 2 (by decide +kernel)⟩

def strip234Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(39/140), (47/168)⟩, ⟨(-3/8), (-5/16)⟩, strip234From16.certified 3 (by decide +kernel)⟩

def strip234Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(1257371789529067/4500000000000000), (47/168)⟩, ⟨(-5/16), (-1/4)⟩, strip234From16.certified 4 (by decide +kernel)⟩

def strip234Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(39/140), (67/240)⟩, ⟨(-3/8), (-5/16)⟩, strip234From16.certified 5 (by decide +kernel)⟩

def strip234Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(67/240), (47/168)⟩, ⟨(-3/8), (-5/16)⟩, strip234From16.certified 6 (by decide +kernel)⟩

def strip234Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(39/140), (47/168)⟩, ⟨(-5/16), (-1/4)⟩, strip234From16.certified 7 (by decide +kernel)⟩

def strip234Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(39/140), (47/168)⟩, ⟨(-1/4), 0⟩, strip234From16.certified 8 (by decide +kernel)⟩

def strip234Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(39/140), (47/168)⟩, ⟨0, (1/8)⟩, strip234From16.certified 9 (by decide +kernel)⟩

def strip234Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(39/140), (67/240)⟩, ⟨(1/8), (5/32)⟩, strip234From16.certified 10 (by decide +kernel)⟩

def strip234Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(39/140), (937/3360)⟩, ⟨(5/32), (3/16)⟩, strip234From16.certified 11 (by decide +kernel)⟩

def strip234Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(937/3360), (67/240)⟩, ⟨(5/32), (3/16)⟩, strip234From16.certified 12 (by decide +kernel)⟩

def strip234Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(67/240), (47/168)⟩, ⟨(1/8), (5/32)⟩, strip234From16.certified 13 (by decide +kernel)⟩

def strip234Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(67/240), (313/1120)⟩, ⟨(5/32), (3/16)⟩, strip234From16.certified 14 (by decide +kernel)⟩

def strip234Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(313/1120), (47/168)⟩, ⟨(5/32), (3/16)⟩, strip234From16.certified 15 (by decide +kernel)⟩

def strip234Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(39/140), (47/168)⟩, ⟨0, (1/4)⟩, strip234From32.certified 0 (by decide +kernel)⟩

def strip234Cell33 : CountRectangle :=
  ⟨33, 6, ⟨(39/140), (47/168)⟩, ⟨(-3/4), (-1/2)⟩, strip234From32.certified 1 (by decide +kernel)⟩

def strip234Cell34 : CountRectangle :=
  ⟨34, 6, ⟨(39/140), (47/168)⟩, ⟨(-1/2), 0⟩, strip234From32.certified 2 (by decide +kernel)⟩

def strip234Box0 : CountCover :=
  ⟨⟨⟨(39/140), (47/168)⟩, ⟨(-184683/100000), (-38143/50000)⟩, (2387/10000), (22043/25000), (25823/50000), (9717/12500), (2387/10000), (14571/100000), (1083024413023255456553657867972572155707949562284327795364203/830986957129843741280396184687049998206961454135748000000000), ⟨(2241480469/5000000000), (2317090269/5000000000)⟩, ⟨(-427927182149727/500000000000000), (-85496789529067/250000000000000)⟩⟩,
   [⟨⟨(39/140), (1873/6720)⟩, [strip234Cell0, strip234Cell2, strip234Cell3, strip234Cell8, strip234Cell14, strip234Cell16, strip234Cell17, strip234Cell18, strip234Cell19]⟩,
    ⟨⟨(1873/6720), (937/3360)⟩, [strip234Cell0, strip234Cell2, strip234Cell4, strip234Cell8, strip234Cell14, strip234Cell16, strip234Cell17, strip234Cell18, strip234Cell19]⟩,
    ⟨⟨(937/3360), (125/448)⟩, [strip234Cell0, strip234Cell5, strip234Cell6, strip234Cell9, strip234Cell14, strip234Cell16, strip234Cell17, strip234Cell18, strip234Cell19]⟩,
    ⟨⟨(125/448), (67/240)⟩, [strip234Cell0, strip234Cell5, strip234Cell7, strip234Cell9, strip234Cell14, strip234Cell16, strip234Cell17, strip234Cell18, strip234Cell19]⟩,
    ⟨⟨(67/240), (1257371789529067/4500000000000000)⟩, [strip234Cell1, strip234Cell10, strip234Cell12, strip234Cell15, strip234Cell16, strip234Cell17, strip234Cell18, strip234Cell19]⟩,
    ⟨⟨(1257371789529067/4500000000000000), (313/1120)⟩, [strip234Cell1, strip234Cell10, strip234Cell12, strip234Cell15, strip234Cell16, strip234Cell17, strip234Cell18, strip234Cell19, strip234Cell20]⟩,
    ⟨⟨(313/1120), (47/168)⟩, [strip234Cell1, strip234Cell11, strip234Cell13, strip234Cell15, strip234Cell16, strip234Cell17, strip234Cell18, strip234Cell19, strip234Cell20]⟩]⟩

theorem strip234Box0_checked : strip234Box0.check 18 = true := by decide +kernel

def strip234Box1 : CountCover :=
  ⟨⟨⟨(39/140), (47/168)⟩, ⟨(-76287/100000), (32111/100000)⟩, (3033/12500), (43973/50000), (51003/100000), (75569/100000), (3033/12500), (2953/20000), (51259239453516905106084610885302297295728768018381414523905449/39343759200645245896713074538656055131975402578039104000000000), ⟨(2241480469/5000000000), (927308323/2000000000)⟩, ⟨(-70741570036701/200000000000000), (29776797559853/200000000000000)⟩⟩,
   [⟨⟨(39/140), (937/3360)⟩, [strip234Cell21, strip234Cell23, strip234Cell24, strip234Cell25, strip234Cell26, strip234Cell27]⟩,
    ⟨⟨(937/3360), (67/240)⟩, [strip234Cell21, strip234Cell23, strip234Cell24, strip234Cell25, strip234Cell26, strip234Cell28]⟩,
    ⟨⟨(67/240), (313/1120)⟩, [strip234Cell22, strip234Cell23, strip234Cell24, strip234Cell25, strip234Cell29, strip234Cell30]⟩,
    ⟨⟨(313/1120), (47/168)⟩, [strip234Cell22, strip234Cell23, strip234Cell24, strip234Cell25, strip234Cell29, strip234Cell31]⟩]⟩

theorem strip234Box1_checked : strip234Box1.check 18 = true := by decide +kernel

def strip234Box2 : CountCover :=
  ⟨⟨⟨(39/140), (47/168)⟩, ⟨(3211/10000), (140507/100000)⟩, (19367/100000), (11321/12500), (5061/10000), (37911/50000), (19367/100000), (11921/100000), (656675798534096146050890565937636655413496677265503427271261/503628158212206585244093932966222993548627182301576000000000), ⟨(2241480469/5000000000), (1151777501/2500000000)⟩, ⟨(7197393785959/50000000000000), (161832801333007/250000000000000)⟩⟩,
   [⟨⟨(39/140), (47/168)⟩, [strip234Cell32, strip234Cell33, strip234Cell34]⟩]⟩

theorem strip234Box2_checked : strip234Box2.check 18 = true := by decide +kernel

def strip234Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip234Box0, strip234Box0_checked⟩,
   ⟨strip234Box1, strip234Box1_checked⟩,
   ⟨strip234Box2, strip234Box2_checked⟩]

end Sharp.Eighteen.CountPlacement

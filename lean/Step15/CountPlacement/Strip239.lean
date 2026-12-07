module

public import Step15.Cover.Strip239

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip239Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(239/840), (2/7)⟩, ⟨(-3/4), (-1/2)⟩, strip239From0.certified 0 (by decide +kernel)⟩

def strip239Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(239/840), (2/7)⟩, ⟨(-1/2), (-3/8)⟩, strip239From0.certified 1 (by decide +kernel)⟩

def strip239Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(239/840), (2/7)⟩, ⟨(-3/8), (-5/16)⟩, strip239From0.certified 2 (by decide +kernel)⟩

def strip239Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(239/840), (2/7)⟩, ⟨(-5/16), (-1/4)⟩, strip239From0.certified 3 (by decide +kernel)⟩

def strip239Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(239/840), (2/7)⟩, ⟨(-1/4), 0⟩, strip239From0.certified 4 (by decide +kernel)⟩

def strip239Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(239/840), (22276500232729/78125000000000)⟩, ⟨(-3/4), (-1/2)⟩, strip239From0.certified 5 (by decide +kernel)⟩

def strip239Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(239/840), (2/7)⟩, ⟨(-1/2), 0⟩, strip239From0.certified 6 (by decide +kernel)⟩

def strip239Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(239/840), (2/7)⟩, ⟨(-1/2), 0⟩, strip239From0.certified 7 (by decide +kernel)⟩

def strip239Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(239/840), (2/7)⟩, ⟨0, (1/4)⟩, strip239From0.certified 8 (by decide +kernel)⟩

def strip239Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(239/840), (2/7)⟩, ⟨(1/4), (1/2)⟩, strip239From0.certified 9 (by decide +kernel)⟩

def strip239Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(239/840), (2/7)⟩, ⟨(-1/2), 0⟩, strip239From0.certified 10 (by decide +kernel)⟩

def strip239Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(239/840), (2/7)⟩, ⟨0, (1/8)⟩, strip239From0.certified 11 (by decide +kernel)⟩

def strip239Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(239/840), (479/1680)⟩, ⟨(1/8), (3/16)⟩, strip239From0.certified 12 (by decide +kernel)⟩

def strip239Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(479/1680), (2/7)⟩, ⟨(1/8), (3/16)⟩, strip239From0.certified 13 (by decide +kernel)⟩

def strip239Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(239/840), (479/1680)⟩, ⟨(-13/16), (-3/4)⟩, strip239From0.certified 14 (by decide +kernel)⟩

def strip239Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(479/1680), (2/7)⟩, ⟨(-13/16), (-3/4)⟩, strip239From0.certified 15 (by decide +kernel)⟩

def strip239Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(239/840), (2/7)⟩, ⟨(-3/4), (-1/2)⟩, strip239From16.certified 0 (by decide +kernel)⟩

def strip239Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(239/840), (2/7)⟩, ⟨(-1/4), 0⟩, strip239From16.certified 1 (by decide +kernel)⟩

def strip239Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(239/840), (2/7)⟩, ⟨0, (1/8)⟩, strip239From16.certified 2 (by decide +kernel)⟩

def strip239Cell19 : CountRectangle :=
  ⟨19, 4, ⟨(239/840), (479/1680)⟩, ⟨(1/8), (3/16)⟩, strip239From16.certified 3 (by decide +kernel)⟩

def strip239Cell20 : CountRectangle :=
  ⟨20, 4, ⟨(479/1680), (2/7)⟩, ⟨(1/8), (3/16)⟩, strip239From16.certified 4 (by decide +kernel)⟩

def strip239Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(239/840), (479/1680)⟩, ⟨(-13/16), (-3/4)⟩, strip239From16.certified 5 (by decide +kernel)⟩

def strip239Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(479/1680), (2/7)⟩, ⟨(-13/16), (-3/4)⟩, strip239From16.certified 6 (by decide +kernel)⟩

def strip239Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(239/840), (2/7)⟩, ⟨(-3/4), (-1/2)⟩, strip239From16.certified 7 (by decide +kernel)⟩

def strip239Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(239/840), (479/1680)⟩, ⟨(-9/16), (-1/2)⟩, strip239From16.certified 8 (by decide +kernel)⟩

def strip239Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(479/1680), (2/7)⟩, ⟨(-9/16), (-1/2)⟩, strip239From16.certified 9 (by decide +kernel)⟩

def strip239Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(239/840), (2/7)⟩, ⟨(-1/2), (-7/16)⟩, strip239From16.certified 10 (by decide +kernel)⟩

def strip239Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(239/840), (2/7)⟩, ⟨(-7/16), (-3/8)⟩, strip239From16.certified 11 (by decide +kernel)⟩

def strip239Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(239/840), (2/7)⟩, ⟨(-3/8), (-5/16)⟩, strip239From16.certified 12 (by decide +kernel)⟩

def strip239Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(239/840), (479/1680)⟩, ⟨(-5/16), (-1/4)⟩, strip239From16.certified 13 (by decide +kernel)⟩

def strip239Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(479/1680), (2/7)⟩, ⟨(-5/16), (-1/4)⟩, strip239From16.certified 14 (by decide +kernel)⟩

def strip239Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(239/840), (479/1680)⟩, ⟨(-1/4), (-3/16)⟩, strip239From16.certified 15 (by decide +kernel)⟩

def strip239Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(479/1680), (2/7)⟩, ⟨(-1/4), (-3/16)⟩, strip239From32.certified 0 (by decide +kernel)⟩

def strip239Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(239/840), (479/1680)⟩, ⟨(-3/16), (-1/8)⟩, strip239From32.certified 1 (by decide +kernel)⟩

def strip239Cell34 : CountRectangle :=
  ⟨34, 5, ⟨(479/1680), (2/7)⟩, ⟨(-3/16), (-1/8)⟩, strip239From32.certified 2 (by decide +kernel)⟩

def strip239Cell35 : CountRectangle :=
  ⟨35, 5, ⟨(239/840), (2/7)⟩, ⟨(-1/8), 0⟩, strip239From32.certified 3 (by decide +kernel)⟩

def strip239Cell36 : CountRectangle :=
  ⟨36, 5, ⟨(239/840), (2/7)⟩, ⟨0, (1/2)⟩, strip239From32.certified 4 (by decide +kernel)⟩

def strip239Box0 : CountCover :=
  ⟨⟨⟨(239/840), (2/7)⟩, ⟨(-8663/5000), (-15931/20000)⟩, (23267/100000), (10693/12500), (1777/3125), (10629/12500), (23267/100000), (15919/100000), (431037306057612398320864499482260935644543407610042608828521/333995381389979568631867379895169665029478020784484500000000), ⟨(90237467/200000000), (2343037377/5000000000)⟩, ⟨(-20297732796951/25000000000000), (-1437573086777/4000000000000)⟩⟩,
   [⟨⟨(239/840), (2/7)⟩, [strip239Cell0, strip239Cell1, strip239Cell2, strip239Cell3, strip239Cell4]⟩]⟩

theorem strip239Box0_checked : strip239Box0.check 15 = true := by decide +kernel

def strip239Box1 : CountCover :=
  ⟨⟨⟨(239/840), (2/7)⟩, ⟨(-166871/100000), (-15931/20000)⟩, (19167/100000), (88439/100000), (1971/4000), (75839/100000), (19167/100000), (2433/20000), (133867260869391580964846307926159447106621552885154994276387/103800967675689354538455601791917778103711439495324625000000), ⟨(90237467/200000000), (72762797/156250000)⟩, ⟨(-12142000698187/15625000000000), (-1437573086777/4000000000000)⟩⟩,
   [⟨⟨(239/840), (22276500232729/78125000000000)⟩, [strip239Cell5, strip239Cell6]⟩,
    ⟨⟨(22276500232729/78125000000000), (2/7)⟩, [strip239Cell6]⟩]⟩

theorem strip239Box1_checked : strip239Box1.check 15 = true := by decide +kernel

def strip239Box2 : CountCover :=
  ⟨⟨⟨(239/840), (2/7)⟩, ⟨(-9957/12500), (9623/25000)⟩, (2037/12500), (90083/100000), (22307/50000), (69483/100000), (2037/12500), (5287/50000), (5449853144807352120320426280999101058430214939780492069437/4201632000102702298029925601698112359995880990732125000000), ⟨(90237467/200000000), (4636222953/10000000000)⟩, ⟨(-46162871943021/125000000000000), (44614373476719/250000000000000)⟩⟩,
   [⟨⟨(239/840), (2/7)⟩, [strip239Cell7, strip239Cell8, strip239Cell9]⟩]⟩

theorem strip239Box2_checked : strip239Box2.check 15 = true := by decide +kernel

def strip239Box3 : CountCover :=
  ⟨⟨⟨(239/840), (2/7)⟩, ⟨(-9957/12500), (9623/25000)⟩, (19531/100000), (22019/25000), (12153/25000), (73239/100000), (19531/100000), (6351/50000), (56794497601162125769793022928116276571705317063926053528607/43932015992540900547412030617909859713064901844974625000000), ⟨(90237467/200000000), (4659423777/10000000000)⟩, ⟨(-46393882547589/125000000000000), (44837635006071/250000000000000)⟩⟩,
   [⟨⟨(239/840), (479/1680)⟩, [strip239Cell10, strip239Cell11, strip239Cell12, strip239Cell14, strip239Cell16]⟩,
    ⟨⟨(479/1680), (2/7)⟩, [strip239Cell10, strip239Cell11, strip239Cell13, strip239Cell15, strip239Cell16]⟩]⟩

theorem strip239Box3_checked : strip239Box3.check 15 = true := by decide +kernel

def strip239Box4 : CountCover :=
  ⟨⟨⟨(239/840), (2/7)⟩, ⟨(-9957/12500), (9623/25000)⟩, (5289/25000), (43717/50000), (8517/20000), (9287/12500), (5289/25000), (6653/50000), (42083/32000), ⟨(90237467/200000000), (4671034497/10000000000)⟩, ⟨(-46509490486629/125000000000000), (44949364964631/250000000000000)⟩⟩,
   [⟨⟨(239/840), (479/1680)⟩, [strip239Cell17, strip239Cell18, strip239Cell19, strip239Cell21, strip239Cell23]⟩,
    ⟨⟨(479/1680), (2/7)⟩, [strip239Cell17, strip239Cell18, strip239Cell20, strip239Cell22, strip239Cell23]⟩]⟩

theorem strip239Box4_checked : strip239Box4.check 15 = true := by decide +kernel

def strip239Box5 : CountCover :=
  ⟨⟨⟨(239/840), (2/7)⟩, ⟨(38491/100000), (156639/100000)⟩, (30373/100000), (40441/50000), (61339/100000), (88833/100000), (30373/100000), (4007/20000), (12277769416523612709886175963633428420657494683/9638803279022419079590586895754839420900000000), ⟨(90237467/200000000), (947270393/2000000000)⟩, ⟨(3473330342297/20000000000000), (148379487089127/200000000000000)⟩⟩,
   [⟨⟨(239/840), (479/1680)⟩, [strip239Cell24, strip239Cell26, strip239Cell27, strip239Cell28, strip239Cell29, strip239Cell31, strip239Cell33, strip239Cell35, strip239Cell36]⟩,
    ⟨⟨(479/1680), (2/7)⟩, [strip239Cell25, strip239Cell26, strip239Cell27, strip239Cell28, strip239Cell30, strip239Cell32, strip239Cell34, strip239Cell35, strip239Cell36]⟩]⟩

theorem strip239Box5_checked : strip239Box5.check 15 = true := by decide +kernel

def strip239Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip239Box0, strip239Box0_checked⟩,
   ⟨strip239Box1, strip239Box1_checked⟩,
   ⟨strip239Box2, strip239Box2_checked⟩,
   ⟨strip239Box3, strip239Box3_checked⟩,
   ⟨strip239Box4, strip239Box4_checked⟩,
   ⟨strip239Box5, strip239Box5_checked⟩]

end Sharp.Step15.CountPlacement

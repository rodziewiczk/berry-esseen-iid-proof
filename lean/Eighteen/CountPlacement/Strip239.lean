module

public import Eighteen.Cover.Strip239

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip239Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(239/840), (2/7)⟩, ⟨(-3/4), (-5/8)⟩, strip239From0.certified 0 (by decide +kernel)⟩

def strip239Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(239/840), (2/7)⟩, ⟨(-5/8), (-1/2)⟩, strip239From0.certified 1 (by decide +kernel)⟩

def strip239Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(239/840), (2/7)⟩, ⟨(-1/2), (-3/8)⟩, strip239From0.certified 2 (by decide +kernel)⟩

def strip239Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(239/840), (479/1680)⟩, ⟨(-3/8), (-5/16)⟩, strip239From0.certified 3 (by decide +kernel)⟩

def strip239Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(479/1680), (2/7)⟩, ⟨(-3/8), (-5/16)⟩, strip239From0.certified 4 (by decide +kernel)⟩

def strip239Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(239/840), (2/7)⟩, ⟨(-5/16), (-1/4)⟩, strip239From0.certified 5 (by decide +kernel)⟩

def strip239Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(239/840), (2/7)⟩, ⟨(-1/4), 0⟩, strip239From0.certified 6 (by decide +kernel)⟩

def strip239Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(239/840), (2/7)⟩, ⟨(-1/2), 0⟩, strip239From0.certified 7 (by decide +kernel)⟩

def strip239Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(239/840), (2/7)⟩, ⟨0, (1/4)⟩, strip239From0.certified 8 (by decide +kernel)⟩

def strip239Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(239/840), (2/7)⟩, ⟨(1/4), (1/2)⟩, strip239From0.certified 9 (by decide +kernel)⟩

def strip239Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(239/840), (479/1680)⟩, ⟨(-3/4), (-11/16)⟩, strip239From0.certified 10 (by decide +kernel)⟩

def strip239Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(479/1680), (2/7)⟩, ⟨(-3/4), (-11/16)⟩, strip239From0.certified 11 (by decide +kernel)⟩

def strip239Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(239/840), (2/7)⟩, ⟨(-11/16), (-5/8)⟩, strip239From0.certified 12 (by decide +kernel)⟩

def strip239Cell13 : CountRectangle :=
  ⟨13, 6, ⟨(239/840), (2/7)⟩, ⟨(-5/8), (-1/2)⟩, strip239From0.certified 13 (by decide +kernel)⟩

def strip239Cell14 : CountRectangle :=
  ⟨14, 6, ⟨(239/840), (2/7)⟩, ⟨(-1/2), 0⟩, strip239From0.certified 14 (by decide +kernel)⟩

def strip239Cell15 : CountRectangle :=
  ⟨15, 6, ⟨(239/840), (2/7)⟩, ⟨0, (1/2)⟩, strip239From0.certified 15 (by decide +kernel)⟩

def strip239Box0 : CountCover :=
  ⟨⟨⟨(239/840), (2/7)⟩, ⟨(-36849/20000), (-75957/100000)⟩, (11839/50000), (22037/25000), (25349/50000), (15299/20000), (11839/50000), (14761/100000), (19482156418408221043984091262508069595354372641584710650651/15139331073288464881861412409899165721686677299422000000000), ⟨(90237467/200000000), (2330429559/5000000000)⟩, ⟨(-85873998819591/100000000000000), (-6854167280919/20000000000000)⟩⟩,
   [⟨⟨(239/840), (479/1680)⟩, [strip239Cell0, strip239Cell1, strip239Cell2, strip239Cell3, strip239Cell5, strip239Cell6]⟩,
    ⟨⟨(479/1680), (2/7)⟩, [strip239Cell0, strip239Cell1, strip239Cell2, strip239Cell4, strip239Cell5, strip239Cell6]⟩]⟩

theorem strip239Box0_checked : strip239Box0.check 18 = true := by decide +kernel

def strip239Box1 : CountCover :=
  ⟨⟨⟨(239/840), (2/7)⟩, ⟨(-37979/50000), (3233/10000)⟩, (4283/25000), (91429/100000), (11007/25000), (17247/25000), (4283/25000), (2169/20000), (78921105231638050002028009214282468036699437318808075116829/60839170298543169271820835374795275854669968045080500000000), ⟨(90237467/200000000), (2310840813/5000000000)⟩, ⟨(-87763423236927/250000000000000), (7470948348429/50000000000000)⟩⟩,
   [⟨⟨(239/840), (2/7)⟩, [strip239Cell7, strip239Cell8, strip239Cell9]⟩]⟩

theorem strip239Box1_checked : strip239Box1.check 18 = true := by decide +kernel

def strip239Box2 : CountCover :=
  ⟨⟨⟨(239/840), (2/7)⟩, ⟨(32329/100000), (97571/50000)⟩, (12381/50000), (21893/25000), (56071/100000), (41063/50000), (12381/50000), (197/1250), (7865697946563822339076034298213519136110014767/6138353070515578245836430628213328793225000000), ⟨(90237467/200000000), (4667315067/10000000000)⟩, ⟨(2917287070643/20000000000000), (455394598402257/500000000000000)⟩⟩,
   [⟨⟨(239/840), (479/1680)⟩, [strip239Cell10, strip239Cell12, strip239Cell13, strip239Cell14, strip239Cell15]⟩,
    ⟨⟨(479/1680), (2/7)⟩, [strip239Cell11, strip239Cell12, strip239Cell13, strip239Cell14, strip239Cell15]⟩]⟩

theorem strip239Box2_checked : strip239Box2.check 18 = true := by decide +kernel

def strip239Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip239Box0, strip239Box0_checked⟩,
   ⟨strip239Box1, strip239Box1_checked⟩,
   ⟨strip239Box2, strip239Box2_checked⟩]

end Sharp.Eighteen.CountPlacement

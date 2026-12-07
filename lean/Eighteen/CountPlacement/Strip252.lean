module

public import Eighteen.Cover.Strip252

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip252Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(3/10), (253/840)⟩, ⟨(-1/2), (-3/8)⟩, strip252From0.certified 0 (by decide +kernel)⟩

def strip252Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(3/10), (253/840)⟩, ⟨(-3/8), (-1/4)⟩, strip252From0.certified 1 (by decide +kernel)⟩

def strip252Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(3/10), (253/840)⟩, ⟨(-1/4), 0⟩, strip252From0.certified 2 (by decide +kernel)⟩

def strip252Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(3/10), (101/336)⟩, ⟨0, (1/16)⟩, strip252From0.certified 3 (by decide +kernel)⟩

def strip252Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(101/336), (253/840)⟩, ⟨0, (1/16)⟩, strip252From0.certified 4 (by decide +kernel)⟩

def strip252Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(56338570783331/187500000000000), (253/840)⟩, ⟨(1/16), (3/32)⟩, strip252From0.certified 5 (by decide +kernel)⟩

def strip252Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(3/10), (253/840)⟩, ⟨0, (1/8)⟩, strip252From0.certified 6 (by decide +kernel)⟩

def strip252Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(3/10), (101/336)⟩, ⟨(1/8), (3/16)⟩, strip252From0.certified 7 (by decide +kernel)⟩

def strip252Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(101/336), (253/840)⟩, ⟨(1/8), (3/16)⟩, strip252From0.certified 8 (by decide +kernel)⟩

def strip252Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(3/10), (253/840)⟩, ⟨(3/16), (1/4)⟩, strip252From0.certified 9 (by decide +kernel)⟩

def strip252Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(3/10), (253/840)⟩, ⟨(1/4), (1/2)⟩, strip252From0.certified 10 (by decide +kernel)⟩

def strip252Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(3/10), (253/840)⟩, ⟨(-1/2), 0⟩, strip252From0.certified 11 (by decide +kernel)⟩

def strip252Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(3/10), (253/840)⟩, ⟨(-1/2), 0⟩, strip252From0.certified 12 (by decide +kernel)⟩

def strip252Box0 : CountCover :=
  ⟨⟨⟨(3/10), (253/840)⟩, ⟨(-183641/100000), (-4719/6250)⟩, (20877/100000), (89273/100000), (11727/25000), (71753/100000), (20877/100000), (6997/50000), (21894291638961694323401780246793485854874036229985745353/17500806155629312202135726421694174440893172675000000000), ⟨(2291287847/5000000000), (4712463333/10000000000)⟩, ⟨(-865401478935453/1000000000000000), (-10812587349993/31250000000000)⟩⟩,
   [⟨⟨(3/10), (56338570783331/187500000000000)⟩, [strip252Cell0, strip252Cell1, strip252Cell2, strip252Cell3]⟩,
    ⟨⟨(56338570783331/187500000000000), (101/336)⟩, [strip252Cell0, strip252Cell1, strip252Cell2, strip252Cell3, strip252Cell5]⟩,
    ⟨⟨(101/336), (253/840)⟩, [strip252Cell0, strip252Cell1, strip252Cell2, strip252Cell4, strip252Cell5]⟩]⟩

theorem strip252Box0_checked : strip252Box0.check 18 = true := by decide +kernel

def strip252Box1 : CountCover :=
  ⟨⟨⟨(3/10), (253/840)⟩, ⟨(-15101/20000), (32631/100000)⟩, (7841/50000), (22971/25000), (8253/20000), (13141/20000), (7841/50000), (10643/100000), (3890593355027289732119750558415919419820837259182036247/3096027438710083590290703301422685203075974825000000000), ⟨(2291287847/5000000000), (4681741081/10000000000)⟩, ⟨(-70698972064181/200000000000000), (152769893214111/1000000000000000)⟩⟩,
   [⟨⟨(3/10), (101/336)⟩, [strip252Cell6, strip252Cell7, strip252Cell9, strip252Cell10, strip252Cell11]⟩,
    ⟨⟨(101/336), (253/840)⟩, [strip252Cell6, strip252Cell8, strip252Cell9, strip252Cell10, strip252Cell11]⟩]⟩

theorem strip252Box1_checked : strip252Box1.check 18 = true := by decide +kernel

def strip252Box2 : CountCover :=
  ⟨⟨⟨(3/10), (253/840)⟩, ⟨(3263/10000), (119477/100000)⟩, (201/2000), (94719/100000), (36487/100000), (61731/100000), (201/2000), (6967/100000), (233418860330025405487101217874392178497243300363/185202780161541690240172404245129568675000000000), ⟨(2291287847/5000000000), (4648205101/10000000000)⟩, ⟨(7476472244761/50000000000000), (555353600852177/1000000000000000)⟩⟩,
   [⟨⟨(3/10), (253/840)⟩, [strip252Cell12]⟩]⟩

theorem strip252Box2_checked : strip252Box2.check 18 = true := by decide +kernel

def strip252Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip252Box0, strip252Box0_checked⟩,
   ⟨strip252Box1, strip252Box1_checked⟩,
   ⟨strip252Box2, strip252Box2_checked⟩]

end Sharp.Eighteen.CountPlacement

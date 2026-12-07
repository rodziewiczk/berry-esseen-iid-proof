module

public import Seventeen.Cover.Strip232

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip232Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(29/105), (233/840)⟩, ⟨(-1/2), 0⟩, strip232From0.certified 0 (by decide +kernel)⟩

def strip232Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(29/105), (233/840)⟩, ⟨0, (1/8)⟩, strip232From0.certified 1 (by decide +kernel)⟩

def strip232Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(29/105), (233/840)⟩, ⟨(1/8), (3/16)⟩, strip232From0.certified 2 (by decide +kernel)⟩

def strip232Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(29/105), (233/840)⟩, ⟨(-13/16), (-3/4)⟩, strip232From0.certified 3 (by decide +kernel)⟩

def strip232Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(29/105), (233/840)⟩, ⟨(-3/4), (-1/2)⟩, strip232From0.certified 4 (by decide +kernel)⟩

def strip232Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(29/105), (233/840)⟩, ⟨(-3/4), (-5/8)⟩, strip232From0.certified 5 (by decide +kernel)⟩

def strip232Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(29/105), (233/840)⟩, ⟨(-5/8), (-1/2)⟩, strip232From0.certified 6 (by decide +kernel)⟩

def strip232Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(29/105), (233/840)⟩, ⟨(-1/2), (-1/4)⟩, strip232From0.certified 7 (by decide +kernel)⟩

def strip232Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(29/105), (233/840)⟩, ⟨(-1/4), 0⟩, strip232From0.certified 8 (by decide +kernel)⟩

def strip232Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(29/105), (233/840)⟩, ⟨(-1/2), 0⟩, strip232From0.certified 9 (by decide +kernel)⟩

def strip232Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(29/105), (233/840)⟩, ⟨0, (1/2)⟩, strip232From0.certified 10 (by decide +kernel)⟩

def strip232Box0 : CountCover :=
  ⟨⟨⟨(29/105), (233/840)⟩, ⟨(-21167/12500), (-38947/50000)⟩, (8859/50000), (90821/100000), (47581/100000), (37023/50000), (8859/50000), (10791/100000), (906839211558374159203962106223631753908390245507455616501313/687618139028185196027503244143016331089794924560900000000000), ⟨(17884487/40000000), (4591983369/10000000000)⟩, ⟨(-97198511971623/125000000000000), (-696547115189/2000000000000)⟩⟩,
   [⟨⟨(29/105), (233/840)⟩, [strip232Cell0, strip232Cell1, strip232Cell2, strip232Cell3, strip232Cell4]⟩]⟩

theorem strip232Box0_checked : strip232Box0.check 17 = true := by decide +kernel

def strip232Box1 : CountCover :=
  ⟨⟨⟨(29/105), (233/840)⟩, ⟨(-15579/20000), (33959/100000)⟩, (21591/100000), (11083/12500), (50547/100000), (75723/100000), (21591/100000), (13327/100000), (71535036272765333803261983311000530005343856226335632237/54422281123241495871373720197659287939800448500000000000), ⟨(17884487/40000000), (4616723383/10000000000)⟩, ⟨(-71923933583757/200000000000000), (156779309363297/1000000000000000)⟩⟩,
   [⟨⟨(29/105), (233/840)⟩, [strip232Cell5, strip232Cell6, strip232Cell7, strip232Cell8]⟩]⟩

theorem strip232Box1_checked : strip232Box1.check 17 = true := by decide +kernel

def strip232Box2 : CountCover :=
  ⟨⟨⟨(29/105), (233/840)⟩, ⟨(16979/50000), (14487/10000)⟩, (777/5000), (5747/6250), (9041/20000), (71477/100000), (777/5000), (4731/50000), (1189080177383721343513105988740781877379712891172979/899489851109161372053622981063120907984700000000000), ⟨(17884487/40000000), (1144502993/2500000000)⟩, ⟨(303660704773/2000000000000), (16580414859591/25000000000000)⟩⟩,
   [⟨⟨(29/105), (233/840)⟩, [strip232Cell9, strip232Cell10]⟩]⟩

theorem strip232Box2_checked : strip232Box2.check 17 = true := by decide +kernel

def strip232Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip232Box0, strip232Box0_checked⟩,
   ⟨strip232Box1, strip232Box1_checked⟩,
   ⟨strip232Box2, strip232Box2_checked⟩]

end Sharp.Seventeen.CountPlacement

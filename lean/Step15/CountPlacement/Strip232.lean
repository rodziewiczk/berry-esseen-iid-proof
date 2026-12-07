module

public import Step15.Cover.Strip232

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip232Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(29/105), (233/840)⟩, ⟨(-3/4), (-1/2)⟩, strip232From0.certified 0 (by decide +kernel)⟩

def strip232Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(29/105), (233/840)⟩, ⟨(-1/2), (-3/8)⟩, strip232From0.certified 1 (by decide +kernel)⟩

def strip232Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(29/105), (233/840)⟩, ⟨(-3/8), (-5/16)⟩, strip232From0.certified 2 (by decide +kernel)⟩

def strip232Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(29/105), (233/840)⟩, ⟨(-5/16), (-1/4)⟩, strip232From0.certified 3 (by decide +kernel)⟩

def strip232Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(29/105), (233/840)⟩, ⟨(-1/4), 0⟩, strip232From0.certified 4 (by decide +kernel)⟩

def strip232Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(29/105), (233/840)⟩, ⟨(-3/4), (-1/2)⟩, strip232From0.certified 5 (by decide +kernel)⟩

def strip232Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(29/105), (233/840)⟩, ⟨(-1/2), (-3/8)⟩, strip232From0.certified 6 (by decide +kernel)⟩

def strip232Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(29/105), (233/840)⟩, ⟨(-3/8), (-5/16)⟩, strip232From0.certified 7 (by decide +kernel)⟩

def strip232Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(29/105), (233/840)⟩, ⟨(-5/16), (-1/4)⟩, strip232From0.certified 8 (by decide +kernel)⟩

def strip232Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(29/105), (233/840)⟩, ⟨(-1/4), 0⟩, strip232From0.certified 9 (by decide +kernel)⟩

def strip232Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(29/105), (233/840)⟩, ⟨(-1/2), 0⟩, strip232From0.certified 10 (by decide +kernel)⟩

def strip232Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(29/105), (233/840)⟩, ⟨0, (1/4)⟩, strip232From0.certified 11 (by decide +kernel)⟩

def strip232Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(29/105), (233/840)⟩, ⟨(1/4), (1/2)⟩, strip232From0.certified 12 (by decide +kernel)⟩

def strip232Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(29/105), (233/840)⟩, ⟨(-1/4), 0⟩, strip232From0.certified 13 (by decide +kernel)⟩

def strip232Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(29/105), (233/840)⟩, ⟨0, (1/8)⟩, strip232From0.certified 14 (by decide +kernel)⟩

def strip232Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(29/105), (233/840)⟩, ⟨(1/8), (3/16)⟩, strip232From0.certified 15 (by decide +kernel)⟩

def strip232Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(29/105), (233/840)⟩, ⟨(-13/16), (-3/4)⟩, strip232From16.certified 0 (by decide +kernel)⟩

def strip232Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(29/105), (233/840)⟩, ⟨(-3/4), (-1/2)⟩, strip232From16.certified 1 (by decide +kernel)⟩

def strip232Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(29/105), (233/840)⟩, ⟨(-3/4), (-1/2)⟩, strip232From16.certified 2 (by decide +kernel)⟩

def strip232Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(29/105), (233/840)⟩, ⟨(-1/2), 0⟩, strip232From16.certified 3 (by decide +kernel)⟩

def strip232Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(29/105), (233/840)⟩, ⟨(-11/16), (-5/8)⟩, strip232From16.certified 4 (by decide +kernel)⟩

def strip232Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(29/105), (233/840)⟩, ⟨(-5/8), (-1/2)⟩, strip232From16.certified 5 (by decide +kernel)⟩

def strip232Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(29/105), (233/840)⟩, ⟨(-1/2), 0⟩, strip232From16.certified 6 (by decide +kernel)⟩

def strip232Box0 : CountCover :=
  ⟨⟨⟨(29/105), (233/840)⟩, ⟨(-170191/100000), (-15931/20000)⟩, (2887/12500), (85891/100000), (14373/25000), (5373/6250), (2887/12500), (7543/50000), (76320607102609562351638270276791349979997669356551/58187172976667943817622725437250860943050000000000), ⟨(17884487/40000000), (4645837847/10000000000)⟩, ⟨(-790679789018777/1000000000000000), (-284917762397/800000000000)⟩⟩,
   [⟨⟨(29/105), (233/840)⟩, [strip232Cell0, strip232Cell1, strip232Cell2, strip232Cell3, strip232Cell4]⟩]⟩

theorem strip232Box0_checked : strip232Box0.check 15 = true := by decide +kernel

def strip232Box1 : CountCover :=
  ⟨⟨⟨(29/105), (233/840)⟩, ⟨(-85297/50000), (-15931/20000)⟩, (11291/50000), (43207/50000), (54709/100000), (82303/100000), (11291/50000), (2789/20000), (6672869919628883601851494586956173748813238458787265213681431/5108008060366566096871586652289401541705157218653300000000000), ⟨(17884487/40000000), (4642148493/10000000000)⟩, ⟨(-395961340007421/500000000000000), (-284917762397/800000000000)⟩⟩,
   [⟨⟨(29/105), (233/840)⟩, [strip232Cell5, strip232Cell6, strip232Cell7, strip232Cell8, strip232Cell9]⟩]⟩

theorem strip232Box1_checked : strip232Box1.check 15 = true := by decide +kernel

def strip232Box2 : CountCover :=
  ⟨⟨⟨(29/105), (233/840)⟩, ⟨(-9957/12500), (9623/25000)⟩, (3179/20000), (90471/100000), (2167/5000), (33957/50000), (3179/20000), (2447/25000), (38492393784421928177351245119400478404411876963608003162197/29152843771055487187211115550732971631822810472100000000000), ⟨(17884487/40000000), (4593880999/10000000000)⟩, ⟨(-45741273107043/125000000000000), (44206916853377/250000000000000)⟩⟩,
   [⟨⟨(29/105), (233/840)⟩, [strip232Cell10, strip232Cell11, strip232Cell12]⟩]⟩

theorem strip232Box2_checked : strip232Box2.check 15 = true := by decide +kernel

def strip232Box3 : CountCover :=
  ⟨⟨⟨(29/105), (233/840)⟩, ⟨(-9957/12500), (9623/25000)⟩, (20607/100000), (8761/10000), (48077/100000), (1823/2500), (20607/100000), (253/2000), (226602088692450250430382072018138795816426704341562964714511/172790084248043448747638047301849838971297584557300000000000), ⟨(17884487/40000000), (4627945113/10000000000)⟩, ⟨(-46080449490141/125000000000000), (44534715822399/250000000000000)⟩⟩,
   [⟨⟨(29/105), (233/840)⟩, [strip232Cell13, strip232Cell14, strip232Cell15, strip232Cell16, strip232Cell17]⟩]⟩

theorem strip232Box3_checked : strip232Box3.check 15 = true := by decide +kernel

def strip232Box4 : CountCover :=
  ⟨⟨⟨(29/105), (233/840)⟩, ⟨(38491/100000), (156639/100000)⟩, (11781/50000), (42781/50000), (57503/100000), (85629/100000), (11781/50000), (7707/50000), (19040592348904150071171308863148548010362138908427/14522817553740671502998552750281913121412500000000), ⟨(17884487/40000000), (4649180139/10000000000)⟩, ⟨(688391789117/4000000000000), (728242927792821/1000000000000000)⟩⟩,
   [⟨⟨(29/105), (233/840)⟩, [strip232Cell18, strip232Cell19]⟩]⟩

theorem strip232Box4_checked : strip232Box4.check 15 = true := by decide +kernel

def strip232Box5 : CountCover :=
  ⟨⟨⟨(29/105), (233/840)⟩, ⟨(38491/100000), (156639/100000)⟩, (127/500), (21107/25000), (11177/20000), (10339/12500), (127/500), (1591/10000), (46561452986848239912368206009202952715385847322647/35753565560488839396228443329470766945225000000000), ⟨(17884487/40000000), (4662339467/10000000000)⟩, ⟨(688391789117/4000000000000), (730304191771413/1000000000000000)⟩⟩,
   [⟨⟨(29/105), (233/840)⟩, [strip232Cell20, strip232Cell21, strip232Cell22]⟩]⟩

theorem strip232Box5_checked : strip232Box5.check 15 = true := by decide +kernel

def strip232Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip232Box0, strip232Box0_checked⟩,
   ⟨strip232Box1, strip232Box1_checked⟩,
   ⟨strip232Box2, strip232Box2_checked⟩,
   ⟨strip232Box3, strip232Box3_checked⟩,
   ⟨strip232Box4, strip232Box4_checked⟩,
   ⟨strip232Box5, strip232Box5_checked⟩]

end Sharp.Step15.CountPlacement

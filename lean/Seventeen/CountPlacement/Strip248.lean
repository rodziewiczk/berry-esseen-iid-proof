module

public import Seventeen.Cover.Strip248

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip248Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(31/105), (83/280)⟩, ⟨(1/4), (1/2)⟩, strip248From0.certified 0 (by decide +kernel)⟩

def strip248Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(31/105), (83/280)⟩, ⟨(-1/2), 0⟩, strip248From0.certified 1 (by decide +kernel)⟩

def strip248Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(31/105), (83/280)⟩, ⟨(-1/2), 0⟩, strip248From0.certified 2 (by decide +kernel)⟩

def strip248Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(31/105), (83/280)⟩, ⟨0, (1/4)⟩, strip248From0.certified 3 (by decide +kernel)⟩

def strip248Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(31/105), (83/280)⟩, ⟨0, (1/2)⟩, strip248From0.certified 4 (by decide +kernel)⟩

def strip248Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(31/105), (83/280)⟩, ⟨(-1/2), 0⟩, strip248From0.certified 5 (by decide +kernel)⟩

def strip248Box0 : CountCover :=
  ⟨⟨⟨(31/105), (83/280)⟩, ⟨(-163259/100000), (-76129/100000)⟩, (3127/20000), (91573/100000), (2177/5000), (13777/20000), (3127/20000), (2593/25000), (2478597651616738354134210324061838301457677047848237/1954569375470736942697354263024119551535200000000000), ⟨(1140374287/2500000000), (233321523/500000000)⟩, ⟨(-38091838523457/50000000000000), (-86815554095023/250000000000000)⟩⟩,
   [⟨⟨(31/105), (83/280)⟩, [strip248Cell0, strip248Cell1]⟩]⟩

theorem strip248Box0_checked : strip248Box0.check 17 = true := by decide +kernel

def strip248Box1 : CountCover :=
  ⟨⟨⟨(31/105), (83/280)⟩, ⟨(-7613/10000), (7027/20000)⟩, (18943/100000), (11217/12500), (4583/10000), (70431/100000), (18943/100000), (63/500), (64514481582803183920838362068791380096655975246920061569304797/50979373261612262965141739927339916240031660815136200000000000), ⟨(1140374287/2500000000), (4687233883/10000000000)⟩, ⟨(-35683911551279/100000000000000), (32937192495841/200000000000000)⟩⟩,
   [⟨⟨(31/105), (83/280)⟩, [strip248Cell2, strip248Cell3]⟩]⟩

theorem strip248Box1_checked : strip248Box1.check 17 = true := by decide +kernel

def strip248Box2 : CountCover :=
  ⟨⟨⟨(31/105), (83/280)⟩, ⟨(17567/50000), (32063/25000)⟩, (607/5000), (93397/100000), (39833/100000), (65207/100000), (607/5000), (8153/100000), (4451572940993742815215060411620929041098844842151/3501171593714518095714236961204661212680000000000), ⟨(1140374287/2500000000), (4644349793/10000000000)⟩, ⟨(20032955099729/125000000000000), (148911787412959/250000000000000)⟩⟩,
   [⟨⟨(31/105), (83/280)⟩, [strip248Cell4, strip248Cell5]⟩]⟩

theorem strip248Box2_checked : strip248Box2.check 17 = true := by decide +kernel

def strip248Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip248Box0, strip248Box0_checked⟩,
   ⟨strip248Box1, strip248Box1_checked⟩,
   ⟨strip248Box2, strip248Box2_checked⟩]

end Sharp.Seventeen.CountPlacement

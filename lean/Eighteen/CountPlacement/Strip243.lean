module

public import Eighteen.Cover.Strip243

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip243Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(81/280), (61/210)⟩, ⟨(-3/4), (-1/2)⟩, strip243From0.certified 0 (by decide +kernel)⟩

def strip243Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(81/280), (61/210)⟩, ⟨(-1/2), (-3/8)⟩, strip243From0.certified 1 (by decide +kernel)⟩

def strip243Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(81/280), (61/210)⟩, ⟨(-3/8), (-1/4)⟩, strip243From0.certified 2 (by decide +kernel)⟩

def strip243Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(81/280), (61/210)⟩, ⟨(-1/4), 0⟩, strip243From0.certified 3 (by decide +kernel)⟩

def strip243Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(81/280), (61/210)⟩, ⟨(-1/2), 0⟩, strip243From0.certified 4 (by decide +kernel)⟩

def strip243Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(81/280), (61/210)⟩, ⟨0, (1/4)⟩, strip243From0.certified 5 (by decide +kernel)⟩

def strip243Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(81/280), (61/210)⟩, ⟨(1/4), (1/2)⟩, strip243From0.certified 6 (by decide +kernel)⟩

def strip243Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(81/280), (61/210)⟩, ⟨(1/4), (1/2)⟩, strip243From0.certified 7 (by decide +kernel)⟩

def strip243Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(81/280), (61/210)⟩, ⟨(-1/2), 0⟩, strip243From0.certified 8 (by decide +kernel)⟩

def strip243Box0 : CountCover :=
  ⟨⟨⟨(81/280), (61/210)⟩, ⟨(-36849/20000), (-75957/100000)⟩, (22881/100000), (17691/20000), (1546/3125), (18749/25000), (22881/100000), (729/5000), (117335238796638377207806848414636799390450147451916086867712989/91986603245388579732045284690776106707075775414044787500000000), ⟨(4534307993/10000000000), (1169432127/2500000000)⟩, ⟨(-43092404447823/50000000000000), (-344412432224301/1000000000000000)⟩⟩,
   [⟨⟨(81/280), (61/210)⟩, [strip243Cell0, strip243Cell1, strip243Cell2, strip243Cell3]⟩]⟩

theorem strip243Box0_checked : strip243Box0.check 18 = true := by decide +kernel

def strip243Box1 : CountCover :=
  ⟨⟨⟨(81/280), (61/210)⟩, ⟨(-37979/50000), (3233/10000)⟩, (1671/10000), (91547/100000), (43183/100000), (68069/100000), (1671/10000), (10839/100000), (498580728652027672419062196985716162064706096475231889778159/388137615884468172887738701515138837130249380856049218750000), ⟨(4534307993/10000000000), (2320469277/5000000000)⟩, ⟨(-88129102671183/250000000000000), (7502077172541/50000000000000)⟩⟩,
   [⟨⟨(81/280), (61/210)⟩, [strip243Cell4, strip243Cell5, strip243Cell6]⟩]⟩

theorem strip243Box1_checked : strip243Box1.check 18 = true := by decide +kernel

def strip243Box2 : CountCover :=
  ⟨⟨⟨(81/280), (61/210)⟩, ⟨(32329/100000), (135077/100000)⟩, (6471/50000), (93551/100000), (20837/50000), (6693/10000), (6471/50000), (8417/100000), (89900569037324601270367296638779165290003853823752159/69888110068081118134970300186345059874534662500000000), ⟨(4534307993/10000000000), (2309165289/5000000000)⟩, ⟨(146589643105697/1000000000000000), (311915119742253/500000000000000)⟩⟩,
   [⟨⟨(81/280), (61/210)⟩, [strip243Cell7, strip243Cell8]⟩]⟩

theorem strip243Box2_checked : strip243Box2.check 18 = true := by decide +kernel

def strip243Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip243Box0, strip243Box0_checked⟩,
   ⟨strip243Box1, strip243Box1_checked⟩,
   ⟨strip243Box2, strip243Box2_checked⟩]

end Sharp.Eighteen.CountPlacement

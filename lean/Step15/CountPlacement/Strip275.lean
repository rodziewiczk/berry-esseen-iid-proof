module

public import Step15.Cover.Strip275

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip275Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(55/168), (551/1680)⟩, ⟨(1/8), (5/32)⟩, strip275From0.certified 0 (by decide +kernel)⟩

def strip275Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(55/168), (551/1680)⟩, ⟨(-27/32), (-13/16)⟩, strip275From0.certified 1 (by decide +kernel)⟩

def strip275Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(551/1680), (23/70)⟩, ⟨(1/8), (5/32)⟩, strip275From0.certified 2 (by decide +kernel)⟩

def strip275Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(551/1680), (23/70)⟩, ⟨(-27/32), (-13/16)⟩, strip275From0.certified 3 (by decide +kernel)⟩

def strip275Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(55/168), (23/70)⟩, ⟨(-13/16), (-3/4)⟩, strip275From0.certified 4 (by decide +kernel)⟩

def strip275Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(55/168), (23/70)⟩, ⟨(-3/4), (-1/2)⟩, strip275From0.certified 5 (by decide +kernel)⟩

def strip275Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(55/168), (23/70)⟩, ⟨(-1/2), 0⟩, strip275From0.certified 6 (by decide +kernel)⟩

def strip275Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(55/168), (23/70)⟩, ⟨(-1/2), (-3/8)⟩, strip275From0.certified 7 (by decide +kernel)⟩

def strip275Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(55/168), (23/70)⟩, ⟨(-3/8), (-1/4)⟩, strip275From0.certified 8 (by decide +kernel)⟩

def strip275Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(55/168), (23/70)⟩, ⟨(-1/4), 0⟩, strip275From0.certified 9 (by decide +kernel)⟩

def strip275Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(55/168), (23/70)⟩, ⟨0, (1/8)⟩, strip275From0.certified 10 (by decide +kernel)⟩

def strip275Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(55/168), (23/70)⟩, ⟨0, (1/4)⟩, strip275From0.certified 11 (by decide +kernel)⟩

def strip275Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(55/168), (23/70)⟩, ⟨(1/4), (1/2)⟩, strip275From0.certified 12 (by decide +kernel)⟩

def strip275Cell13 : CountRectangle :=
  ⟨13, 6, ⟨(55/168), (23/70)⟩, ⟨(-1/2), 0⟩, strip275From0.certified 13 (by decide +kernel)⟩

def strip275Box0 : CountCover :=
  ⟨⟨⟨(55/168), (23/70)⟩, ⟨(-40357/25000), (-7727/10000)⟩, (1133/6250), (22043/25000), (23099/50000), (69817/100000), (1133/6250), (6851/50000), (416380709741/350000000000), ⟨(586571959/1250000000), (4823873737/10000000000)⟩, ⟨(-194677072404109/250000000000000), (-4532441527193/12500000000000)⟩⟩,
   [⟨⟨(55/168), (551/1680)⟩, [strip275Cell0, strip275Cell1, strip275Cell4, strip275Cell5, strip275Cell6]⟩,
    ⟨⟨(551/1680), (23/70)⟩, [strip275Cell2, strip275Cell3, strip275Cell4, strip275Cell5, strip275Cell6]⟩]⟩

theorem strip275Box0_checked : strip275Box0.check 15 = true := by decide +kernel

def strip275Box1 : CountCover :=
  ⟨⟨⟨(55/168), (23/70)⟩, ⟨(-77271/100000), (20041/50000)⟩, (20733/100000), (10811/12500), (47989/100000), (71429/100000), (20733/100000), (629/4000), (416380709741/350000000000), ⟨(586571959/1250000000), (4841841023/10000000000)⟩, ⟨(-374133897688233/1000000000000000), (97035335941943/500000000000000)⟩⟩,
   [⟨⟨(55/168), (23/70)⟩, [strip275Cell7, strip275Cell8, strip275Cell9, strip275Cell10]⟩]⟩

theorem strip275Box1_checked : strip275Box1.check 15 = true := by decide +kernel

def strip275Box2 : CountCover :=
  ⟨⟨⟨(55/168), (23/70)⟩, ⟨(40081/100000), (128309/100000)⟩, (13177/100000), (45709/50000), (20531/50000), (64067/100000), (13177/100000), (10019/100000), (416380709741/350000000000), ⟨(586571959/1250000000), (957907953/2000000000)⟩, ⟨(23510390688679/125000000000000), (122908211541477/200000000000000)⟩⟩,
   [⟨⟨(55/168), (23/70)⟩, [strip275Cell11, strip275Cell12, strip275Cell13]⟩]⟩

theorem strip275Box2_checked : strip275Box2.check 15 = true := by decide +kernel

def strip275Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip275Box0, strip275Box0_checked⟩,
   ⟨strip275Box1, strip275Box1_checked⟩,
   ⟨strip275Box2, strip275Box2_checked⟩]

end Sharp.Step15.CountPlacement

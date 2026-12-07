module

public import Eighteen.Cover.Strip229

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip229Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(229/840), (23/84)⟩, ⟨0, (1/4)⟩, strip229From0.certified 0 (by decide +kernel)⟩

def strip229Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(229/840), (23/84)⟩, ⟨(1/4), (1/2)⟩, strip229From0.certified 1 (by decide +kernel)⟩

def strip229Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(229/840), (23/84)⟩, ⟨(-1/2), 0⟩, strip229From0.certified 2 (by decide +kernel)⟩

def strip229Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(229/840), (23/84)⟩, ⟨(-1/2), (-3/8)⟩, strip229From0.certified 3 (by decide +kernel)⟩

def strip229Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(229/840), (23/84)⟩, ⟨(-3/8), (-5/16)⟩, strip229From0.certified 4 (by decide +kernel)⟩

def strip229Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(229/840), (23/84)⟩, ⟨(-5/16), (-1/4)⟩, strip229From0.certified 5 (by decide +kernel)⟩

def strip229Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(229/840), (23/84)⟩, ⟨(-1/4), 0⟩, strip229From0.certified 6 (by decide +kernel)⟩

def strip229Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(229/840), (23/84)⟩, ⟨0, (1/8)⟩, strip229From0.certified 7 (by decide +kernel)⟩

def strip229Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(229/840), (23/84)⟩, ⟨0, (1/2)⟩, strip229From0.certified 8 (by decide +kernel)⟩

def strip229Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(229/840), (23/84)⟩, ⟨(-1/2), 0⟩, strip229From0.certified 9 (by decide +kernel)⟩

def strip229Box0 : CountCover :=
  ⟨⟨⟨(229/840), (23/84)⟩, ⟨(-166273/100000), (-15291/20000)⟩, (7043/50000), (46569/50000), (10823/25000), (3493/5000), (7043/50000), (849/10000), (173228506094353039263688236245110952018650094350788299/129609712474820043757424292155715696689805552000000000), ⟨(278316579/625000000), (2273012451/5000000000)⟩, ⟨(-377940599265123/500000000000000), (-4255738809489/12500000000000)⟩⟩,
   [⟨⟨(229/840), (23/84)⟩, [strip229Cell0, strip229Cell1, strip229Cell2]⟩]⟩

theorem strip229Box0_checked : strip229Box0.check 18 = true := by decide +kernel

def strip229Box1 : CountCover :=
  ⟨⟨⟨(229/840), (23/84)⟩, ⟨(-9557/12500), (31997/100000)⟩, (24273/100000), (8807/10000), (25913/50000), (76533/100000), (24273/100000), (3609/25000), (263499498478676856171422864383313486693266565422366118657346821/199603524668277381226009271671104532371576961272386208000000000), ⟨(278316579/625000000), (575981321/1250000000)⟩, ⟨(-5504653484797/15625000000000), (18429674328037/125000000000000)⟩⟩,
   [⟨⟨(229/840), (23/84)⟩, [strip229Cell3, strip229Cell4, strip229Cell5, strip229Cell6, strip229Cell7]⟩]⟩

theorem strip229Box1_checked : strip229Box1.check 18 = true := by decide +kernel

def strip229Box2 : CountCover :=
  ⟨⟨⟨(229/840), (23/84)⟩, ⟨(7999/25000), (132023/100000)⟩, (1469/12500), (94229/100000), (40681/100000), (8419/12500), (1469/12500), (7141/100000), (423854155593109254841748512036857098426654234057779/316368275500389627271132440874938874319802000000000), ⟨(278316579/625000000), (4531740917/10000000000)⟩, ⟨(2226254315421/15625000000000), (598294031085091/1000000000000000)⟩⟩,
   [⟨⟨(229/840), (23/84)⟩, [strip229Cell8, strip229Cell9]⟩]⟩

theorem strip229Box2_checked : strip229Box2.check 18 = true := by decide +kernel

def strip229Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip229Box0, strip229Box0_checked⟩,
   ⟨strip229Box1, strip229Box1_checked⟩,
   ⟨strip229Box2, strip229Box2_checked⟩]

end Sharp.Eighteen.CountPlacement

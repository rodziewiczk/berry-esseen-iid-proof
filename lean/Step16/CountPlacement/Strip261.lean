module

public import Step16.Cover.Strip261

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip261Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(87/280), (131/420)⟩, ⟨(-13/16), (-3/4)⟩, strip261From0.certified 0 (by decide +kernel)⟩

def strip261Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(87/280), (131/420)⟩, ⟨(-3/4), (-1/2)⟩, strip261From0.certified 1 (by decide +kernel)⟩

def strip261Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(87/280), (131/420)⟩, ⟨(-1/2), 0⟩, strip261From0.certified 2 (by decide +kernel)⟩

def strip261Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(87/280), (131/420)⟩, ⟨(-1/2), (-1/4)⟩, strip261From0.certified 3 (by decide +kernel)⟩

def strip261Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(87/280), (131/420)⟩, ⟨(-1/4), 0⟩, strip261From0.certified 4 (by decide +kernel)⟩

def strip261Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(87/280), (131/420)⟩, ⟨0, (1/8)⟩, strip261From0.certified 5 (by decide +kernel)⟩

def strip261Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(87/280), (131/420)⟩, ⟨(1/8), (3/16)⟩, strip261From0.certified 6 (by decide +kernel)⟩

def strip261Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(87/280), (131/420)⟩, ⟨0, (1/4)⟩, strip261From0.certified 7 (by decide +kernel)⟩

def strip261Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(87/280), (131/420)⟩, ⟨(1/4), (1/2)⟩, strip261From0.certified 8 (by decide +kernel)⟩

def strip261Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(87/280), (131/420)⟩, ⟨(-1/2), 0⟩, strip261From0.certified 9 (by decide +kernel)⟩

def strip261Box0 : CountCover :=
  ⟨⟨⟨(87/280), (131/420)⟩, ⟨(-16203/10000), (-3839/5000)⟩, (17039/100000), (17989/20000), (1791/4000), (34653/50000), (17039/100000), (12007/100000), (96632985045958941288370725982183775216853918816363157844913091/78715326792490604753682021698431759174654697569150743750000000), ⟨(925572079/2000000000), (2373128507/5000000000)⟩, ⟨(-38451801198921/50000000000000), (-3553271211281/10000000000000)⟩⟩,
   [⟨⟨(87/280), (131/420)⟩, [strip261Cell0, strip261Cell1, strip261Cell2]⟩]⟩

theorem strip261Box0_checked : strip261Box0.check 16 = true := by decide +kernel

def strip261Box1 : CountCover :=
  ⟨⟨⟨(87/280), (131/420)⟩, ⟨(-76781/100000), (36433/100000)⟩, (1271/6250), (43941/50000), (23617/50000), (1783/2500), (1271/6250), (1807/12500), (51015814711394914282858775117139750254629322887189685148967/41610820633747204478932220066186633823427499144581250000000), ⟨(925572079/2000000000), (4767915493/10000000000)⟩, ⟨(-366085319468033/1000000000000000), (173709465156469/1000000000000000)⟩⟩,
   [⟨⟨(87/280), (131/420)⟩, [strip261Cell3, strip261Cell4, strip261Cell5, strip261Cell6]⟩]⟩

theorem strip261Box1_checked : strip261Box1.check 16 = true := by decide +kernel

def strip261Box2 : CountCover :=
  ⟨⟨⟨(87/280), (131/420)⟩, ⟨(2277/6250), (323/250)⟩, (2623/20000), (2882/3125), (40733/100000), (65081/100000), (2623/20000), (9341/100000), (27181467713415566266670999414667221297587818764286033/22086839986916784869426237986837590115467325000000000), ⟨(925572079/2000000000), (4720350161/10000000000)⟩, ⟨(2107527623883/12500000000000), (1524673102003/2500000000000)⟩⟩,
   [⟨⟨(87/280), (131/420)⟩, [strip261Cell7, strip261Cell8, strip261Cell9]⟩]⟩

theorem strip261Box2_checked : strip261Box2.check 16 = true := by decide +kernel

def strip261Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip261Box0, strip261Box0_checked⟩,
   ⟨strip261Box1, strip261Box1_checked⟩,
   ⟨strip261Box2, strip261Box2_checked⟩]

end Sharp.Step16.CountPlacement

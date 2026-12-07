module

public import Seventeen.Cover.Strip236

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip236Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(59/210), (79/280)⟩, ⟨0, (1/8)⟩, strip236From0.certified 0 (by decide +kernel)⟩

def strip236Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(59/210), (79/280)⟩, ⟨(1/8), (3/16)⟩, strip236From0.certified 1 (by decide +kernel)⟩

def strip236Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(59/210), (79/280)⟩, ⟨(-13/16), (-3/4)⟩, strip236From0.certified 2 (by decide +kernel)⟩

def strip236Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(59/210), (79/280)⟩, ⟨(-3/4), (-1/2)⟩, strip236From0.certified 3 (by decide +kernel)⟩

def strip236Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(59/210), (79/280)⟩, ⟨(-3/4), (-1/2)⟩, strip236From0.certified 4 (by decide +kernel)⟩

def strip236Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(59/210), (79/280)⟩, ⟨(-1/2), (-1/4)⟩, strip236From0.certified 5 (by decide +kernel)⟩

def strip236Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(59/210), (79/280)⟩, ⟨(-1/4), 0⟩, strip236From0.certified 6 (by decide +kernel)⟩

def strip236Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(59/210), (79/280)⟩, ⟨(-1/2), 0⟩, strip236From0.certified 7 (by decide +kernel)⟩

def strip236Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(59/210), (79/280)⟩, ⟨0, (1/2)⟩, strip236From0.certified 8 (by decide +kernel)⟩

def strip236Box0 : CountCover :=
  ⟨⟨⟨(59/210), (79/280)⟩, ⟨(-16789/10000), (-38947/50000)⟩, (17469/100000), (9087/10000), (5837/12500), (36439/50000), (17469/100000), (5411/50000), (1997141838414954357814512148075806632385159514199/1530439304536077567186537162230721521413750000000), ⟨(4494642817/10000000000), (4613178381/10000000000)⟩, ⟨(-77450651838609/100000000000000), (-175052853793699/500000000000000)⟩⟩,
   [⟨⟨(59/210), (79/280)⟩, [strip236Cell0, strip236Cell1, strip236Cell2, strip236Cell3]⟩]⟩

theorem strip236Box0_checked : strip236Box0.check 17 = true := by decide +kernel

def strip236Box1 : CountCover :=
  ⟨⟨⟨(59/210), (79/280)⟩, ⟨(-15579/20000), (33959/100000)⟩, (21199/100000), (88791/100000), (49571/100000), (14917/20000), (21199/100000), (6649/50000), (134086212190445502808661840166535303127518231818154344949/103055156836648462484748063171794457785765035790429687500), ⟨(4494642817/10000000000), (2318449187/5000000000)⟩, ⟨(-36119119884273/100000000000000), (78732215941333/500000000000000)⟩⟩,
   [⟨⟨(59/210), (79/280)⟩, [strip236Cell4, strip236Cell5, strip236Cell6]⟩]⟩

theorem strip236Box1_checked : strip236Box1.check 17 = true := by decide +kernel

def strip236Box2 : CountCover :=
  ⟨⟨⟨(59/210), (79/280)⟩, ⟨(16979/50000), (3497/2500)⟩, (14497/100000), (23101/25000), (21789/50000), (17427/25000), (14497/100000), (2263/25000), (73697126536472936496290483440433307495261151260749/56287501475740369883954651637952617587781250000000), ⟨(4494642817/10000000000), (574273879/1250000000)⟩, ⟨(76314540389843/500000000000000), (2008235754863/3125000000000)⟩⟩,
   [⟨⟨(59/210), (79/280)⟩, [strip236Cell7, strip236Cell8]⟩]⟩

theorem strip236Box2_checked : strip236Box2.check 17 = true := by decide +kernel

def strip236Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip236Box0, strip236Box0_checked⟩,
   ⟨strip236Box1, strip236Box1_checked⟩,
   ⟨strip236Box2, strip236Box2_checked⟩]

end Sharp.Seventeen.CountPlacement

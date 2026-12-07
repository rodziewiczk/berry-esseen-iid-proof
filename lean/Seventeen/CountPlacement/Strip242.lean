module

public import Seventeen.Cover.Strip242

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip242Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(121/420), (81/280)⟩, ⟨(1/8), (3/16)⟩, strip242From0.certified 0 (by decide +kernel)⟩

def strip242Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(121/420), (81/280)⟩, ⟨(-13/16), (-3/4)⟩, strip242From0.certified 1 (by decide +kernel)⟩

def strip242Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(121/420), (81/280)⟩, ⟨(-3/4), (-1/2)⟩, strip242From0.certified 2 (by decide +kernel)⟩

def strip242Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(121/420), (81/280)⟩, ⟨(-1/2), 0⟩, strip242From0.certified 3 (by decide +kernel)⟩

def strip242Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(121/420), (81/280)⟩, ⟨(-1/2), (-1/4)⟩, strip242From0.certified 4 (by decide +kernel)⟩

def strip242Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(121/420), (81/280)⟩, ⟨(-1/4), 0⟩, strip242From0.certified 5 (by decide +kernel)⟩

def strip242Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(121/420), (81/280)⟩, ⟨0, (1/4)⟩, strip242From0.certified 6 (by decide +kernel)⟩

def strip242Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(121/420), (81/280)⟩, ⟨0, (1/2)⟩, strip242From0.certified 7 (by decide +kernel)⟩

def strip242Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(121/420), (81/280)⟩, ⟨(-1/2), 0⟩, strip242From0.certified 8 (by decide +kernel)⟩

def strip242Box0 : CountCover :=
  ⟨⟨⟨(121/420), (81/280)⟩, ⟨(-10321/6250), (-9553/12500)⟩, (16547/100000), (4561/5000), (22543/50000), (70851/100000), (16547/100000), (2123/20000), (25959767481641571231694994541209330136820705981950107/20182819480229482807961780329608332846867800000000000), ⟨(4528756693/10000000000), (4640398897/10000000000)⟩, ⟨(-47893557015937/62500000000000), (-43263212688229/125000000000000)⟩⟩,
   [⟨⟨(121/420), (81/280)⟩, [strip242Cell0, strip242Cell1, strip242Cell2, strip242Cell3]⟩]⟩

theorem strip242Box0_checked : strip242Box0.check 17 = true := by decide +kernel

def strip242Box1 : CountCover :=
  ⟨⟨⟨(121/420), (81/280)⟩, ⟨(-3057/4000), (34939/100000)⟩, (19943/100000), (89333/100000), (4749/10000), (72383/100000), (19943/100000), (1287/10000), (84199305477349946995379159727561215641744356070088031167768771/65620039455238687663689193532070985396480396733747400000000000), ⟨(4528756693/10000000000), (186474949/400000000)⟩, ⟨(-570053919093/1600000000000), (6515248243111/40000000000000)⟩⟩,
   [⟨⟨(121/420), (81/280)⟩, [strip242Cell4, strip242Cell5, strip242Cell6]⟩]⟩

theorem strip242Box1_checked : strip242Box1.check 17 = true := by decide +kernel

def strip242Box2 : CountCover :=
  ⟨⟨⟨(121/420), (81/280)⟩, ⟨(17469/50000), (26641/20000)⟩, (13083/100000), (46507/50000), (41381/100000), (6721/10000), (13083/100000), (8481/100000), (5951979691077972812946289145230305067858924163167/4612527765329672132912322138325063589175000000000), ⟨(4528756693/10000000000), (2309195597/5000000000)⟩, ⟨(79112850670017/500000000000000), (61519279899677/100000000000000)⟩⟩,
   [⟨⟨(121/420), (81/280)⟩, [strip242Cell7, strip242Cell8]⟩]⟩

theorem strip242Box2_checked : strip242Box2.check 17 = true := by decide +kernel

def strip242Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip242Box0, strip242Box0_checked⟩,
   ⟨strip242Box1, strip242Box1_checked⟩,
   ⟨strip242Box2, strip242Box2_checked⟩]

end Sharp.Seventeen.CountPlacement

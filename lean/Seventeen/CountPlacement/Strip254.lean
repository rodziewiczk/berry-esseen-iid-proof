module

public import Seventeen.Cover.Strip254

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip254Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(127/420), (17/56)⟩, ⟨(1/4), (1/2)⟩, strip254From0.certified 0 (by decide +kernel)⟩

def strip254Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(127/420), (17/56)⟩, ⟨(-1/2), 0⟩, strip254From0.certified 1 (by decide +kernel)⟩

def strip254Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(127/420), (17/56)⟩, ⟨(-1/2), 0⟩, strip254From0.certified 2 (by decide +kernel)⟩

def strip254Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(127/420), (17/56)⟩, ⟨0, (1/8)⟩, strip254From0.certified 3 (by decide +kernel)⟩

def strip254Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(127/420), (509/1680)⟩, ⟨(1/8), (3/16)⟩, strip254From0.certified 4 (by decide +kernel)⟩

def strip254Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(509/1680), (17/56)⟩, ⟨(1/8), (3/16)⟩, strip254From0.certified 5 (by decide +kernel)⟩

def strip254Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(127/420), (17/56)⟩, ⟨(-13/16), (-3/4)⟩, strip254From0.certified 6 (by decide +kernel)⟩

def strip254Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(127/420), (17/56)⟩, ⟨(-3/4), (-1/2)⟩, strip254From0.certified 7 (by decide +kernel)⟩

def strip254Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(127/420), (17/56)⟩, ⟨0, (1/2)⟩, strip254From0.certified 8 (by decide +kernel)⟩

def strip254Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(127/420), (17/56)⟩, ⟨(-1/2), 0⟩, strip254From0.certified 9 (by decide +kernel)⟩

def strip254Box0 : CountCover :=
  ⟨⟨⟨(127/420), (17/56)⟩, ⟨(-19999/12500), (-75731/100000)⟩, (14617/100000), (91991/100000), (20963/50000), (66739/100000), (14617/100000), (401/4000), (77300765179008027560171917090364735423948316924661/61807929348835389337910740427714888667891250000000), ⟨(2296446777/5000000000), (4690565549/10000000000)⟩, ⟨(-93806620414451/125000000000000), (-173912210868987/500000000000000)⟩⟩,
   [⟨⟨(127/420), (17/56)⟩, [strip254Cell0, strip254Cell1]⟩]⟩

theorem strip254Box0_checked : strip254Box0.check 17 = true := by decide +kernel

def strip254Box1 : CountCover :=
  ⟨⟨⟨(127/420), (17/56)⟩, ⟨(-18933/25000), (35401/100000)⟩, (179/1000), (18033/20000), (1771/4000), (34267/50000), (179/1000), (491/4000), (18745846262457081805546910638411439238161618438884913161033/15014860035274735137518746986152364322349445513767500000000), ⟨(2296446777/5000000000), (2355553163/5000000000)⟩, ⟨(-44597688035079/125000000000000), (83388937523363/500000000000000)⟩⟩,
   [⟨⟨(127/420), (509/1680)⟩, [strip254Cell2, strip254Cell3, strip254Cell4, strip254Cell6, strip254Cell7]⟩,
    ⟨⟨(509/1680), (17/56)⟩, [strip254Cell2, strip254Cell3, strip254Cell5, strip254Cell6, strip254Cell7]⟩]⟩

theorem strip254Box1_checked : strip254Box1.check 17 = true := by decide +kernel

def strip254Box2 : CountCover :=
  ⟨⟨⟨(127/420), (17/56)⟩, ⟨(177/500), (24757/20000)⟩, (1131/10000), (9373/10000), (38397/100000), (31677/50000), (1131/10000), (3929/50000), (3013735162021085459825950828390160726595748372449/2405130364085719007087855505233723947471250000000), ⟨(2296446777/5000000000), (2334891633/5000000000)⟩, ⟨(406471079529/2500000000000), (57804912158181/100000000000000)⟩⟩,
   [⟨⟨(127/420), (17/56)⟩, [strip254Cell8, strip254Cell9]⟩]⟩

theorem strip254Box2_checked : strip254Box2.check 17 = true := by decide +kernel

def strip254Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip254Box0, strip254Box0_checked⟩,
   ⟨strip254Box1, strip254Box1_checked⟩,
   ⟨strip254Box2, strip254Box2_checked⟩]

end Sharp.Seventeen.CountPlacement

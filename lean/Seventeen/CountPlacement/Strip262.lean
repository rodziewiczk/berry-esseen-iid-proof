module

public import Seventeen.Cover.Strip262

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip262Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(131/420), (263/840)⟩, ⟨(-1/2), 0⟩, strip262From0.certified 0 (by decide +kernel)⟩

def strip262Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(131/420), (263/840)⟩, ⟨(-1/2), 0⟩, strip262From0.certified 1 (by decide +kernel)⟩

def strip262Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(131/420), (263/840)⟩, ⟨0, (1/16)⟩, strip262From0.certified 2 (by decide +kernel)⟩

def strip262Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(131/420), (5/16)⟩, ⟨(1/16), (1/8)⟩, strip262From0.certified 3 (by decide +kernel)⟩

def strip262Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(5/16), (263/840)⟩, ⟨(1/16), (1/8)⟩, strip262From0.certified 4 (by decide +kernel)⟩

def strip262Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(131/420), (1049/3360)⟩, ⟨(1/8), (5/32)⟩, strip262From0.certified 5 (by decide +kernel)⟩

def strip262Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(1049/3360), (5/16)⟩, ⟨(1/8), (5/32)⟩, strip262From0.certified 6 (by decide +kernel)⟩

def strip262Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(131/420), (1049/3360)⟩, ⟨(5/32), (3/16)⟩, strip262From0.certified 7 (by decide +kernel)⟩

def strip262Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(1049/3360), (5/16)⟩, ⟨(5/32), (3/16)⟩, strip262From0.certified 8 (by decide +kernel)⟩

def strip262Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(5/16), (1051/3360)⟩, ⟨(1/8), (5/32)⟩, strip262From0.certified 9 (by decide +kernel)⟩

def strip262Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(1051/3360), (263/840)⟩, ⟨(1/8), (5/32)⟩, strip262From0.certified 10 (by decide +kernel)⟩

def strip262Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(5/16), (1051/3360)⟩, ⟨(5/32), (3/16)⟩, strip262From0.certified 11 (by decide +kernel)⟩

def strip262Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(1051/3360), (263/840)⟩, ⟨(5/32), (3/16)⟩, strip262From0.certified 12 (by decide +kernel)⟩

def strip262Cell13 : CountRectangle :=
  ⟨13, 6, ⟨(131/420), (263/840)⟩, ⟨(-13/16), (-3/4)⟩, strip262From0.certified 13 (by decide +kernel)⟩

def strip262Cell14 : CountRectangle :=
  ⟨14, 6, ⟨(131/420), (263/840)⟩, ⟨(-3/4), (-1/2)⟩, strip262From0.certified 14 (by decide +kernel)⟩

def strip262Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(131/420), (263/840)⟩, ⟨0, (1/2)⟩, strip262From0.certified 15 (by decide +kernel)⟩

def strip262Cell16 : CountRectangle :=
  ⟨16, 6, ⟨(131/420), (263/840)⟩, ⟨(-1/2), 0⟩, strip262From16.certified 0 (by decide +kernel)⟩

def strip262Box0 : CountCover :=
  ⟨⟨⟨(131/420), (263/840)⟩, ⟨(-15791/10000), (-75583/100000)⟩, (3393/25000), (46199/50000), (8057/20000), (64329/100000), (3393/25000), (2431/25000), (2154196541648048303448775463550848094135430101377/1754141313912655081491521301917467835880000000000), ⟨(1158177937/2500000000), (36897019/78125000)⟩, ⟨(-582640827029/781250000000), (-87538563012271/250000000000000)⟩⟩,
   [⟨⟨(131/420), (263/840)⟩, [strip262Cell0]⟩]⟩

theorem strip262Box0_checked : strip262Box0.check 17 = true := by decide +kernel

def strip262Box1 : CountCover :=
  ⟨⟨⟨(131/420), (263/840)⟩, ⟨(-2362/3125), (35499/100000)⟩, (16799/100000), (90591/100000), (21247/50000), (33121/50000), (16799/100000), (5991/50000), (242636293818914958666221848046468102572014652994744025730297/197845138468386151028259740969711293671518317511880000000000), ⟨(1158177937/2500000000), (4742872281/10000000000)⟩, ⟨(-5601332163861/15625000000000), (168367223103219/1000000000000000)⟩⟩,
   [⟨⟨(131/420), (1049/3360)⟩, [strip262Cell1, strip262Cell2, strip262Cell3, strip262Cell5, strip262Cell7, strip262Cell13, strip262Cell14]⟩,
    ⟨⟨(1049/3360), (5/16)⟩, [strip262Cell1, strip262Cell2, strip262Cell3, strip262Cell6, strip262Cell8, strip262Cell13, strip262Cell14]⟩,
    ⟨⟨(5/16), (1051/3360)⟩, [strip262Cell1, strip262Cell2, strip262Cell4, strip262Cell9, strip262Cell11, strip262Cell13, strip262Cell14]⟩,
    ⟨⟨(1051/3360), (263/840)⟩, [strip262Cell1, strip262Cell2, strip262Cell4, strip262Cell10, strip262Cell12, strip262Cell13, strip262Cell14]⟩]⟩

theorem strip262Box1_checked : strip262Box1.check 17 = true := by decide +kernel

def strip262Box2 : CountCover :=
  ⟨⟨⟨(131/420), (263/840)⟩, ⟨(17749/50000), (118863/100000)⟩, (5229/50000), (47031/50000), (36951/100000), (15299/25000), (5229/50000), (7593/100000), (688136941839/560000000000), ⟨(1158177937/2500000000), (2351692873/5000000000)⟩, ⟨(20556500203813/125000000000000), (279529269963399/500000000000000)⟩⟩,
   [⟨⟨(131/420), (263/840)⟩, [strip262Cell15, strip262Cell16]⟩]⟩

theorem strip262Box2_checked : strip262Box2.check 17 = true := by decide +kernel

def strip262Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip262Box0, strip262Box0_checked⟩,
   ⟨strip262Box1, strip262Box1_checked⟩,
   ⟨strip262Box2, strip262Box2_checked⟩]

end Sharp.Seventeen.CountPlacement

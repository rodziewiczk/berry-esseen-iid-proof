module

public import Seventeen.Cover.Strip237

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip237Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(79/280), (17/60)⟩, ⟨0, (1/8)⟩, strip237From0.certified 0 (by decide +kernel)⟩

def strip237Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(79/280), (17/60)⟩, ⟨(1/8), (3/16)⟩, strip237From0.certified 1 (by decide +kernel)⟩

def strip237Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(79/280), (17/60)⟩, ⟨(-13/16), (-3/4)⟩, strip237From0.certified 2 (by decide +kernel)⟩

def strip237Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(79/280), (17/60)⟩, ⟨(-3/4), (-1/2)⟩, strip237From0.certified 3 (by decide +kernel)⟩

def strip237Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(79/280), (17/60)⟩, ⟨(-3/4), (-1/2)⟩, strip237From0.certified 4 (by decide +kernel)⟩

def strip237Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(79/280), (17/60)⟩, ⟨(-1/2), (-1/4)⟩, strip237From0.certified 5 (by decide +kernel)⟩

def strip237Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(79/280), (17/60)⟩, ⟨(-1/4), 0⟩, strip237From0.certified 6 (by decide +kernel)⟩

def strip237Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(79/280), (17/60)⟩, ⟨(-1/2), 0⟩, strip237From0.certified 7 (by decide +kernel)⟩

def strip237Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(79/280), (17/60)⟩, ⟨0, (1/2)⟩, strip237From0.certified 8 (by decide +kernel)⟩

def strip237Box0 : CountCover :=
  ⟨⟨⟨(79/280), (17/60)⟩, ⟨(-16789/10000), (-15357/20000)⟩, (701/4000), (45401/50000), (23323/50000), (9109/12500), (701/4000), (10993/100000), (13806936500073061657689663115282609706111278950329762010118559/10603962169685021685227438739914070118687888811697450000000000), ⟨(4500425149/10000000000), (2309569111/5000000000)⟩, ⟨(-38775355804579/50000000000000), (-69113029013193/200000000000000)⟩⟩,
   [⟨⟨(79/280), (17/60)⟩, [strip237Cell0, strip237Cell1, strip237Cell2, strip237Cell3]⟩]⟩

theorem strip237Box0_checked : strip237Box0.check 17 = true := by decide +kernel

def strip237Box1 : CountCover :=
  ⟨⟨⟨(79/280), (17/60)⟩, ⟨(-38393/50000), (17349/50000)⟩, (20797/100000), (22243/25000), (49101/100000), (37037/50000), (20797/100000), (412/3125), (394193354366952764807456938404446039399995755452815300449439/303471932587775488191268792526678016239923519017075000000000), ⟨(4500425149/10000000000), (1159981371/2500000000)⟩, ⟨(-44535164776803/125000000000000), (20124516805479/125000000000000)⟩⟩,
   [⟨⟨(79/280), (17/60)⟩, [strip237Cell4, strip237Cell5, strip237Cell6]⟩]⟩

theorem strip237Box1_checked : strip237Box1.check 17 = true := by decide +kernel

def strip237Box2 : CountCover :=
  ⟨⟨⟨(79/280), (17/60)⟩, ⟨(34697/100000), (69133/50000)⟩, (14103/100000), (18517/20000), (21523/50000), (4321/6250), (14103/100000), (4433/50000), (89509257115018837233638142912199323968476971975931/68519572976621369593168612517731614329550000000000), ⟨(4500425149/10000000000), (919459489/2000000000)⟩, ⟨(156151251394853/1000000000000000), (63564992853037/100000000000000)⟩⟩,
   [⟨⟨(79/280), (17/60)⟩, [strip237Cell7, strip237Cell8]⟩]⟩

theorem strip237Box2_checked : strip237Box2.check 17 = true := by decide +kernel

def strip237Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip237Box0, strip237Box0_checked⟩,
   ⟨strip237Box1, strip237Box1_checked⟩,
   ⟨strip237Box2, strip237Box2_checked⟩]

end Sharp.Seventeen.CountPlacement

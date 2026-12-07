module

public import Seventeen.Cover.Strip240

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip240Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(2/7), (241/840)⟩, ⟨0, (1/8)⟩, strip240From0.certified 0 (by decide +kernel)⟩

def strip240Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(2/7), (241/840)⟩, ⟨(1/8), (3/16)⟩, strip240From0.certified 1 (by decide +kernel)⟩

def strip240Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(2/7), (241/840)⟩, ⟨(-13/16), (-3/4)⟩, strip240From0.certified 2 (by decide +kernel)⟩

def strip240Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(2/7), (241/840)⟩, ⟨(-3/4), (-1/2)⟩, strip240From0.certified 3 (by decide +kernel)⟩

def strip240Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(2/7), (241/840)⟩, ⟨(-1/2), 0⟩, strip240From0.certified 4 (by decide +kernel)⟩

def strip240Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(2/7), (241/840)⟩, ⟨(-1/2), (-1/4)⟩, strip240From0.certified 5 (by decide +kernel)⟩

def strip240Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(2/7), (241/840)⟩, ⟨(-1/4), 0⟩, strip240From0.certified 6 (by decide +kernel)⟩

def strip240Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(2/7), (241/840)⟩, ⟨0, (1/4)⟩, strip240From0.certified 7 (by decide +kernel)⟩

def strip240Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(2/7), (241/840)⟩, ⟨0, (1/2)⟩, strip240From0.certified 8 (by decide +kernel)⟩

def strip240Box0 : CountCover :=
  ⟨⟨⟨(2/7), (241/840)⟩, ⟨(-20807/12500), (-9553/12500)⟩, (16843/100000), (91109/100000), (45547/100000), (17889/25000), (16843/100000), (10677/100000), (442060159459594200814139865482974409955103679083067/342040635245342737143183981106237370282287500000000), ⟨(2258769757/5000000000), (2315696799/5000000000)⟩, ⟨(-48182703296793/62500000000000), (-21578027488621/62500000000000)⟩⟩,
   [⟨⟨(2/7), (241/840)⟩, [strip240Cell0, strip240Cell1, strip240Cell2, strip240Cell3, strip240Cell4]⟩]⟩

theorem strip240Box0_checked : strip240Box0.check 17 = true := by decide +kernel

def strip240Box1 : CountCover :=
  ⟨⟨⟨(2/7), (241/840)⟩, ⟨(-3057/4000), (34939/100000)⟩, (20157/100000), (89261/100000), (9593/20000), (14581/20000), (20157/100000), (6451/50000), (121259678419700462144080910533628142834132483052076833477757/94035189022648383508381821768620294723870152906162500000000), ⟨(2258769757/5000000000), (2326195813/5000000000)⟩, ⟨(-7111180600341/20000000000000), (81274955510407/500000000000000)⟩⟩,
   [⟨⟨(2/7), (241/840)⟩, [strip240Cell5, strip240Cell6, strip240Cell7]⟩]⟩

theorem strip240Box1_checked : strip240Box1.check 17 = true := by decide +kernel

def strip240Box2 : CountCover :=
  ⟨⟨⟨(2/7), (241/840)⟩, ⟨(17469/50000), (67467/50000)⟩, (2683/20000), (92881/100000), (20981/50000), (67883/100000), (2683/20000), (1717/20000), (432623317116145563970309224229028833174203176404753/333605784831434420136495500801353191521212500000000), ⟨(2258769757/5000000000), (921914521/2000000000)⟩, ⟨(39458448885033/250000000000000), (62198806988307/100000000000000)⟩⟩,
   [⟨⟨(2/7), (241/840)⟩, [strip240Cell8]⟩]⟩

theorem strip240Box2_checked : strip240Box2.check 17 = true := by decide +kernel

def strip240Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip240Box0, strip240Box0_checked⟩,
   ⟨strip240Box1, strip240Box1_checked⟩,
   ⟨strip240Box2, strip240Box2_checked⟩]

end Sharp.Seventeen.CountPlacement

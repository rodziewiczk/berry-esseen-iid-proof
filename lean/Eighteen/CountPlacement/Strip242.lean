module

public import Eighteen.Cover.Strip242

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip242Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(121/420), (81/280)⟩, ⟨(-3/4), (-1/2)⟩, strip242From0.certified 0 (by decide +kernel)⟩

def strip242Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(121/420), (81/280)⟩, ⟨(-1/2), (-3/8)⟩, strip242From0.certified 1 (by decide +kernel)⟩

def strip242Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(121/420), (81/280)⟩, ⟨(-3/8), (-1/4)⟩, strip242From0.certified 2 (by decide +kernel)⟩

def strip242Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(121/420), (81/280)⟩, ⟨(-1/4), 0⟩, strip242From0.certified 3 (by decide +kernel)⟩

def strip242Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(121/420), (81/280)⟩, ⟨(-1/2), 0⟩, strip242From0.certified 4 (by decide +kernel)⟩

def strip242Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(121/420), (81/280)⟩, ⟨0, (1/4)⟩, strip242From0.certified 5 (by decide +kernel)⟩

def strip242Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(121/420), (81/280)⟩, ⟨(1/4), (1/2)⟩, strip242From0.certified 6 (by decide +kernel)⟩

def strip242Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(121/420), (81/280)⟩, ⟨(1/4), (1/2)⟩, strip242From0.certified 7 (by decide +kernel)⟩

def strip242Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(121/420), (81/280)⟩, ⟨(-1/2), 0⟩, strip242From0.certified 8 (by decide +kernel)⟩

def strip242Box0 : CountCover :=
  ⟨⟨⟨(121/420), (81/280)⟩, ⟨(-36849/20000), (-75957/100000)⟩, (22897/100000), (22119/25000), (49587/100000), (75169/100000), (22897/100000), (7253/50000), (261202193958041024357055587297967323464219219125447555972173/204286489976218223309695467179642645377782656148075000000000), ⟨(4528756693/10000000000), (934494613/2000000000)⟩, ⟨(-34435191994437/40000000000000), (-343990772130201/1000000000000000)⟩⟩,
   [⟨⟨(121/420), (81/280)⟩, [strip242Cell0, strip242Cell1, strip242Cell2, strip242Cell3]⟩]⟩

theorem strip242Box0_checked : strip242Box0.check 18 = true := by decide +kernel

def strip242Box1 : CountCover :=
  ⟨⟨⟨(121/420), (81/280)⟩, ⟨(-37979/50000), (3233/10000)⟩, (16839/100000), (45751/50000), (21713/50000), (68317/100000), (16839/100000), (10881/100000), (26358961228950866955330029700684265752597450244681900103886359/20468012895205528518801987585627078973860343868828600000000000), ⟨(4528756693/10000000000), (4636318473/10000000000)⟩, ⟨(-176082739286067/500000000000000), (14989217623209/100000000000000)⟩⟩,
   [⟨⟨(121/420), (81/280)⟩, [strip242Cell4, strip242Cell5, strip242Cell6]⟩]⟩

theorem strip242Box1_checked : strip242Box1.check 18 = true := by decide +kernel

def strip242Box2 : CountCover :=
  ⟨⟨⟨(121/420), (81/280)⟩, ⟨(32329/100000), (70293/50000)⟩, (3503/25000), (23267/25000), (8669/20000), (857/1250), (3503/25000), (4523/50000), (1916963489718197725632171907028685937656292861932991/1488518690422320452447719464779974782847650000000000), ⟨(4528756693/10000000000), (1154837473/2500000000)⟩, ⟨(146410175127997/1000000000000000), (81176990489589/125000000000000)⟩⟩,
   [⟨⟨(121/420), (81/280)⟩, [strip242Cell7, strip242Cell8]⟩]⟩

theorem strip242Box2_checked : strip242Box2.check 18 = true := by decide +kernel

def strip242Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip242Box0, strip242Box0_checked⟩,
   ⟨strip242Box1, strip242Box1_checked⟩,
   ⟨strip242Box2, strip242Box2_checked⟩]

end Sharp.Eighteen.CountPlacement

module

public import Step15.Cover.Strip229

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip229Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(229/840), (23/84)⟩, ⟨(-3/4), (-1/2)⟩, strip229From0.certified 0 (by decide +kernel)⟩

def strip229Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(229/840), (23/84)⟩, ⟨(-1/2), (-3/8)⟩, strip229From0.certified 1 (by decide +kernel)⟩

def strip229Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(229/840), (23/84)⟩, ⟨(-3/8), (-1/4)⟩, strip229From0.certified 2 (by decide +kernel)⟩

def strip229Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(229/840), (23/84)⟩, ⟨(-3/4), (-1/2)⟩, strip229From0.certified 3 (by decide +kernel)⟩

def strip229Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(229/840), (23/84)⟩, ⟨(-1/2), (-3/8)⟩, strip229From0.certified 4 (by decide +kernel)⟩

def strip229Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(229/840), (23/84)⟩, ⟨(-3/8), (-1/4)⟩, strip229From0.certified 5 (by decide +kernel)⟩

def strip229Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(229/840), (23/84)⟩, ⟨(-1/2), 0⟩, strip229From0.certified 6 (by decide +kernel)⟩

def strip229Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(229/840), (23/84)⟩, ⟨0, (1/4)⟩, strip229From0.certified 7 (by decide +kernel)⟩

def strip229Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(229/840), (23/84)⟩, ⟨(1/4), (1/2)⟩, strip229From0.certified 8 (by decide +kernel)⟩

def strip229Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(229/840), (23/84)⟩, ⟨(-1/2), (-1/4)⟩, strip229From0.certified 9 (by decide +kernel)⟩

def strip229Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(229/840), (23/84)⟩, ⟨(-1/4), 0⟩, strip229From0.certified 10 (by decide +kernel)⟩

def strip229Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(229/840), (23/84)⟩, ⟨0, (1/8)⟩, strip229From0.certified 11 (by decide +kernel)⟩

def strip229Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(229/840), (23/84)⟩, ⟨(1/8), (3/16)⟩, strip229From0.certified 12 (by decide +kernel)⟩

def strip229Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(229/840), (23/84)⟩, ⟨(-13/16), (-3/4)⟩, strip229From0.certified 13 (by decide +kernel)⟩

def strip229Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(229/840), (23/84)⟩, ⟨(-3/4), (-1/2)⟩, strip229From0.certified 14 (by decide +kernel)⟩

def strip229Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(229/840), (23/84)⟩, ⟨(-3/4), (-1/2)⟩, strip229From0.certified 15 (by decide +kernel)⟩

def strip229Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(229/840), (23/84)⟩, ⟨(-1/2), 0⟩, strip229From16.certified 0 (by decide +kernel)⟩

def strip229Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(229/840), (23/84)⟩, ⟨(-3/4), (-11/16)⟩, strip229From16.certified 1 (by decide +kernel)⟩

def strip229Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(229/840), (23/84)⟩, ⟨(-11/16), (-5/8)⟩, strip229From16.certified 2 (by decide +kernel)⟩

def strip229Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(229/840), (23/84)⟩, ⟨(-5/8), (-1/2)⟩, strip229From16.certified 3 (by decide +kernel)⟩

def strip229Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(229/840), (23/84)⟩, ⟨(-1/2), 0⟩, strip229From16.certified 4 (by decide +kernel)⟩

def strip229Box0 : CountCover :=
  ⟨⟨⟨(229/840), (23/84)⟩, ⟨(-21411/12500), (-80761/100000)⟩, (1117/5000), (21623/25000), (227/400), (8513/10000), (1117/5000), (14317/100000), (764710181053863550264936847263488100468382846261/578079071548443574607872321360462292920500000000), ⟨(278316579/625000000), (1444721/3125000)⟩, ⟨(-30932921331/39062500000), (-22477125236619/62500000000000)⟩⟩,
   [⟨⟨(229/840), (23/84)⟩, [strip229Cell0, strip229Cell1, strip229Cell2]⟩]⟩

theorem strip229Box0_checked : strip229Box0.check 15 = true := by decide +kernel

def strip229Box1 : CountCover :=
  ⟨⟨⟨(229/840), (23/84)⟩, ⟨(-34409/20000), (-80761/100000)⟩, (443/2000), (86791/100000), (27067/50000), (40871/50000), (443/2000), (6719/50000), (108012284621458033171053511050523694131768716320178254445241331/81998125678443544880018881261371417546437104983646288000000000), ⟨(278316579/625000000), (4621737067/10000000000)⟩, ⟨(-159029350738403/200000000000000), (-22477125236619/62500000000000)⟩⟩,
   [⟨⟨(229/840), (23/84)⟩, [strip229Cell3, strip229Cell4, strip229Cell5]⟩]⟩

theorem strip229Box1_checked : strip229Box1.check 15 = true := by decide +kernel

def strip229Box2 : CountCover :=
  ⟨⟨⟨(229/840), (23/84)⟩, ⟨(-40381/50000), (7551/20000)⟩, (8359/50000), (11249/12500), (21657/50000), (13519/20000), (8359/50000), (10151/100000), (9699387721721200030989497719679409875183816091887407620499/7291917215416335191500620926716274432064645237590400000000), ⟨(278316579/625000000), (4582392409/10000000000)⟩, ⟨(-185041587867829/500000000000000), (34601645080359/200000000000000)⟩⟩,
   [⟨⟨(229/840), (23/84)⟩, [strip229Cell6, strip229Cell7, strip229Cell8]⟩]⟩

theorem strip229Box2_checked : strip229Box2.check 15 = true := by decide +kernel

def strip229Box3 : CountCover :=
  ⟨⟨⟨(229/840), (23/84)⟩, ⟨(-40381/50000), (7551/20000)⟩, (2083/10000), (3501/4000), (11957/25000), (36237/50000), (2083/10000), (3151/25000), (6944568471531414561462507041336452264805587414920873042019/5254855265224664915067627476922648255796906944748800000000), ⟨(278316579/625000000), (1153051753/2500000000)⟩, ⟨(-46561382837893/125000000000000), (8706693786903/50000000000000)⟩⟩,
   [⟨⟨(229/840), (23/84)⟩, [strip229Cell9, strip229Cell10, strip229Cell11, strip229Cell12, strip229Cell13, strip229Cell14]⟩]⟩

theorem strip229Box3_checked : strip229Box3.check 15 = true := by decide +kernel

def strip229Box4 : CountCover :=
  ⟨⟨⟨(229/840), (23/84)⟩, ⟨(18877/50000), (15627/10000)⟩, (23371/100000), (42887/50000), (11407/20000), (21233/25000), (23371/100000), (3009/20000), (3044702351937018409572500931327756371887648890209/2303949492830173567897207312555818539802000000000), ⟨(278316579/625000000), (2315267453/5000000000)⟩, ⟨(5253782061783/31250000000000), (36180684488031/50000000000000)⟩⟩,
   [⟨⟨(229/840), (23/84)⟩, [strip229Cell15, strip229Cell16]⟩]⟩

theorem strip229Box4_checked : strip229Box4.check 15 = true := by decide +kernel

def strip229Box5 : CountCover :=
  ⟨⟨⟨(229/840), (23/84)⟩, ⟨(18877/50000), (15627/10000)⟩, (12617/50000), (84637/100000), (3459/6250), (657/800), (12617/50000), (15553/100000), (22325483280352574821455402012554623923433744588463/17009758808008892637697301798841537372564000000000), ⟨(278316579/625000000), (116098163/250000000)⟩, ⟨(5253782061783/31250000000000), (1814265993201/2500000000000)⟩⟩,
   [⟨⟨(229/840), (23/84)⟩, [strip229Cell17, strip229Cell18, strip229Cell19, strip229Cell20]⟩]⟩

theorem strip229Box5_checked : strip229Box5.check 15 = true := by decide +kernel

def strip229Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip229Box0, strip229Box0_checked⟩,
   ⟨strip229Box1, strip229Box1_checked⟩,
   ⟨strip229Box2, strip229Box2_checked⟩,
   ⟨strip229Box3, strip229Box3_checked⟩,
   ⟨strip229Box4, strip229Box4_checked⟩,
   ⟨strip229Box5, strip229Box5_checked⟩]

end Sharp.Step15.CountPlacement

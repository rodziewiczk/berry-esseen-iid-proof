module

public import Step16.CountPlacement.Strip238

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip238

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input12 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (17/60), (159/560), (1/8), (63166267/400000000), (18036103249/10000000000), (-203125000/876755019), 2⟩],
   [⟨4, (17/60), (159/560), (3/16), (8826437/40000000), (18036103249/10000000000), (-1554687500/7890795171), 2⟩],
   (-24179907256441969172970102597902798213/35835440448865579680000000000000000000)⟩

theorem checked12 : input12.check 16 strip238Cell12 strip238Box3.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (159/560), (191/672), (5/32), (1943749929/10000000000), (18041803153/10000000000), (-5136718750/23679866637), 2⟩],
   [⟨4, (159/560), (191/672), (3/16), (2258287549/10000000000), (18041803153/10000000000), (-4726562500/23679866637), 2⟩],
   (-45148960438284375746917473786986074847/65175447237294864755234375000000000000)⟩

theorem checked13 : input13.check 16 strip238Cell13 strip238Box3.domain := by decide +kernel

def input14 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨4, (191/672), (239/840), (5/32), (485976423/2500000000), (4511873351/2500000000), (-415937500/1894986807), 2⟩],
   [⟨4, (191/672), (239/840), (3/16), (2258425517/10000000000), (4511873351/2500000000), (-383125000/1894986807), 2⟩],
   (-171159956587126826551715562654136265781/244027637769263027923046875000000000000)⟩

theorem checked14 : input14.check 16 strip238Cell14 strip238Box3.domain := by decide +kernel

def input15 : CountLeafInput :=
  ⟨(47/64),
   [(5/4)],
   [⟨5, (17/60), (159/560), (-13/16), (-3837203459/5000000000), (18036103249/10000000000), (-1554687500/7890795171), 2⟩],
   [⟨5, (17/60), (159/560), (-25/32), (-229438041/312500000), (18036103249/10000000000), (-472656250/2630265057), 2⟩],
   (-35263345103673828125/57336704718184927488)⟩

theorem checked15 : input15.check 16 strip238Cell15 strip238Box3.domain := by decide +kernel

def input16 : CountLeafInput :=
  ⟨(47/64),
   [1],
   [⟨5, (17/60), (159/560), (-25/32), (-229438041/312500000), (18036103249/10000000000), (-472656250/2630265057), 2⟩],
   [⟨5, (17/60), (159/560), (-3/4), (-438036951/625000000), (18036103249/10000000000), (-1281250000/7890795171), 2⟩],
   (-937241364763671875/1686373668181909632)⟩

theorem checked16 : input16.check 16 strip238Cell16 strip238Box3.domain := by decide +kernel

def input17 : CountLeafInput :=
  ⟨(47/64),
   [(5/4)],
   [⟨5, (159/560), (239/840), (-13/16), (-3840526549/5000000000), (4511873351/2500000000), (-383125000/1894986807), 2⟩],
   [⟨5, (159/560), (239/840), (-25/32), (-3674824509/5000000000), (4511873351/2500000000), (-350312500/1894986807), 2⟩],
   (-1187067715424636718750/1878728969422099428197)⟩

theorem checked17 : input17.check 16 strip238Cell17 strip238Box3.domain := by decide +kernel

def input18 : CountLeafInput :=
  ⟨(47/64),
   [1],
   [⟨5, (159/560), (239/840), (-25/32), (-3674824509/5000000000), (4511873351/2500000000), (-350312500/1894986807), 2⟩],
   [⟨5, (159/560), (239/840), (-3/4), (-3508591223/5000000000), (4511873351/2500000000), (-317500000/1894986807), 2⟩],
   (-1076286078642195312500/1878728969422099428197)⟩

theorem checked18 : input18.check 16 strip238Cell18 strip238Box3.domain := by decide +kernel

def input19 : CountLeafInput :=
  ⟨(47/64),
   [1],
   [⟨5, (17/60), (239/840), (-3/4), (-889768317/1250000000), (4511873351/2500000000), (-317500000/1894986807), 2⟩],
   [⟨5, (17/60), (239/840), (-1/2), (-4428275147/10000000000), (4511873351/2500000000), (-55000000/1894986807), 2⟩],
   (-4226566089937500000/64619153844048119419)⟩

theorem checked19 : input19.check 16 strip238Cell19 strip238Box3.domain := by decide +kernel

def input20 : CountLeafInput :=
  ⟨(47/64),
   [],
   [⟨5, (17/60), (239/840), (-1/2), (-4428275147/10000000000), (4511873351/2500000000), (-55000000/1894986807), 2⟩],
   [⟨5, (17/60), (239/840), 0, (29063181/312500000), (4511873351/2500000000), (94000000000000000000000/378997361484094749340371), 3⟩],
   (17986214280421827/52120399598750000)⟩

theorem checked20 : input20.check 16 strip238Cell20 strip238Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip238Box3.domain 16)
  | 12 => some ⟨strip238Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip238Cell13, input13.certify checked13⟩
  | 14 => some ⟨strip238Cell14, input14.certify checked14⟩
  | 15 => some ⟨strip238Cell15, input15.certify checked15⟩
  | 16 => some ⟨strip238Cell16, input16.certify checked16⟩
  | 17 => some ⟨strip238Cell17, input17.certify checked17⟩
  | 18 => some ⟨strip238Cell18, input18.certify checked18⟩
  | 19 => some ⟨strip238Cell19, input19.certify checked19⟩
  | 20 => some ⟨strip238Cell20, input20.certify checked20⟩
  | _ => none

theorem covers3 : strip238Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step16.Leaves.Strip238

module

public import Step16.CountPlacement.Strip238

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip238

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input21 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (17/60), (159/560), (1/8), (63166267/400000000), (18036103249/10000000000), (-203125000/876755019), 2⟩],
   [⟨4, (17/60), (159/560), (3/16), (8826437/40000000), (18036103249/10000000000), (-1554687500/7890795171), 2⟩],
   (-3868894804575610060884689387614288397/5722524844673961787100000000000000000)⟩

theorem checked21 : input21.check 16 strip238Cell21 strip238Box4.domain := by decide +kernel

def input22 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨4, (159/560), (239/840), (1/8), (78970631/500000000), (4511873351/2500000000), (-448750000/1894986807), 2⟩],
   [⟨4, (159/560), (239/840), (3/16), (2206758449/10000000000), (4511873351/2500000000), (-383125000/1894986807), 2⟩],
   (-3096016342536883141028326056768045747/4464479220017816445062500000000000000)⟩

theorem checked22 : input22.check 16 strip238Cell22 strip238Box4.domain := by decide +kernel

def input23 : CountLeafInput :=
  ⟨(47/64),
   [(5/4)],
   [⟨5, (17/60), (159/560), (-13/16), (-3837203459/5000000000), (18036103249/10000000000), (-1554687500/7890795171), 2⟩],
   [⟨5, (17/60), (159/560), (-3/4), (-438036951/625000000), (18036103249/10000000000), (-1281250000/7890795171), 2⟩],
   (-1868256694234375000/3366191085102330463)⟩

theorem checked23 : input23.check 16 strip238Cell23 strip238Box4.domain := by decide +kernel

def input24 : CountLeafInput :=
  ⟨(47/64),
   [(5/4)],
   [⟨5, (159/560), (239/840), (-13/16), (-3840526549/5000000000), (4511873351/2500000000), (-383125000/1894986807), 2⟩],
   [⟨5, (159/560), (239/840), (-3/4), (-3508591223/5000000000), (4511873351/2500000000), (-317500000/1894986807), 2⟩],
   (-122584245780175000000/214295002560855189363)⟩

theorem checked24 : input24.check 16 strip238Cell24 strip238Box4.domain := by decide +kernel

def input25 : CountLeafInput :=
  ⟨(47/64),
   [1],
   [⟨5, (17/60), (239/840), (-3/4), (-889768317/1250000000), (4511873351/2500000000), (-317500000/1894986807), 2⟩],
   [⟨5, (17/60), (239/840), (-1/2), (-4428275147/10000000000), (4511873351/2500000000), (-55000000/1894986807), 2⟩],
   (-1127084290650000000/17198317541114132969)⟩

theorem checked25 : input25.check 16 strip238Cell25 strip238Box4.domain := by decide +kernel

def input26 : CountLeafInput :=
  ⟨(47/64),
   [],
   [⟨5, (17/60), (239/840), (-1/2), (-4428275147/10000000000), (4511873351/2500000000), (-55000000/1894986807), 2⟩],
   [⟨5, (17/60), (239/840), 0, (29063181/312500000), (4511873351/2500000000), (94000000000000000000000/378997361484094749340371), 3⟩],
   (1027118068490943/2978308548500000)⟩

theorem checked26 : input26.check 16 strip238Cell26 strip238Box4.domain := by decide +kernel

def lookup4 : ℕ → Option (CertifiedRectangle strip238Box4.domain 16)
  | 21 => some ⟨strip238Cell21, input21.certify checked21⟩
  | 22 => some ⟨strip238Cell22, input22.certify checked22⟩
  | 23 => some ⟨strip238Cell23, input23.certify checked23⟩
  | 24 => some ⟨strip238Cell24, input24.certify checked24⟩
  | 25 => some ⟨strip238Cell25, input25.certify checked25⟩
  | 26 => some ⟨strip238Cell26, input26.certify checked26⟩
  | _ => none

theorem covers4 : strip238Box4.checkLeaves lookup4 := by decide +kernel

end Sharp.Step16.Leaves.Strip238

module

public import Step15.CountPlacement.Strip223

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip223

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input38 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨4, (223/840), (149/560), (1/8), (935913779/5000000000), (17114792877/10000000000), (97656250000000000000/1247953647254885728059), 2⟩],
   [⟨4, (223/840), (149/560), (3/16), (1254351517/5000000000), (17114792877/10000000000), (429687500000000000000/3743860941764657184177), 2⟩],
   (144519637500000/303791598367063)⟩

theorem checked38 : input38.check 15 strip223Cell38 strip223Box4.domain := by decide +kernel

def input39 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨4, (149/560), (4/15), (1/8), (929257819/5000000000), (4281744193/2500000000), (9765625000000000000/133804506053787381693), 2⟩],
   [⟨4, (149/560), (4/15), (3/16), (2495245031/10000000000), (4281744193/2500000000), (4882812500000000000/44601502017929127231), 2⟩],
   (5585300000000/12300745340991)⟩

theorem checked39 : input39.check 15 strip223Cell39 strip223Box4.domain := by decide +kernel

def input40 : CountLeafInput :=
  ⟨(39/64),
   [(5/4)],
   [⟨5, (223/840), (149/560), (-13/16), (-1711204131/2500000000), (17114792877/10000000000), (429687500000000000000/3743860941764657184177), 2⟩],
   [⟨5, (223/840), (149/560), (-3/4), (-1511792779/2500000000), (17114792877/10000000000), (566406250000000000000/3743860941764657184177), 2⟩],
   (188503875000000/303791598367063)⟩

theorem checked40 : input40.check 15 strip223Cell40 strip223Box4.domain := by decide +kernel

def input41 : CountLeafInput :=
  ⟨(39/64),
   [(5/4)],
   [⟨5, (149/560), (4/15), (-13/16), (-3435693019/5000000000), (4281744193/2500000000), (4882812500000000000/44601502017929127231), 2⟩],
   [⟨5, (149/560), (4/15), (-3/4), (-6076218111/10000000000), (4281744193/2500000000), (19531250000000000000/133804506053787381693), 2⟩],
   (80986850000000/135308198750901)⟩

theorem checked41 : input41.check 15 strip223Cell41 strip223Box4.domain := by decide +kernel

def input42 : CountLeafInput :=
  ⟨(39/64),
   [(3/2)],
   [⟨5, (223/840), (4/15), (-3/4), (-617622577/1000000000), (4281744193/2500000000), (19531250000000000000/133804506053787381693), 2⟩],
   [⟨5, (223/840), (4/15), (-1/2), (-3038244813/10000000000), (4281744193/2500000000), (39062500000000000000/133804506053787381693), 3⟩],
   (364440825000000/303791598367063)⟩

theorem checked42 : input42.check 15 strip223Cell42 strip223Box4.domain := by decide +kernel

def input43 : CountLeafInput :=
  ⟨(39/64),
   [(3/2)],
   [⟨5, (223/840), (4/15), (-1/2), (-3038244813/10000000000), (4281744193/2500000000), (39062500000000000000/133804506053787381693), 3⟩],
   [⟨5, (223/840), (4/15), 0, (55466893/200000000), (4281744193/2500000000), (78125000000000000000/133804506053787381693), 4⟩],
   (252805959943588176867/151895799183531500000)⟩

theorem checked43 : input43.check 15 strip223Cell43 strip223Box4.domain := by decide +kernel

def lookup4 : ℕ → Option (CertifiedRectangle strip223Box4.domain 15)
  | 38 => some ⟨strip223Cell38, input38.certify checked38⟩
  | 39 => some ⟨strip223Cell39, input39.certify checked39⟩
  | 40 => some ⟨strip223Cell40, input40.certify checked40⟩
  | 41 => some ⟨strip223Cell41, input41.certify checked41⟩
  | 42 => some ⟨strip223Cell42, input42.certify checked42⟩
  | 43 => some ⟨strip223Cell43, input43.certify checked43⟩
  | _ => none

theorem covers4 : strip223Box4.checkLeaves lookup4 := by decide +kernel

end Sharp.Step15.Leaves.Strip223

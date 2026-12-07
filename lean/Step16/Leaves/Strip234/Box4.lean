module

public import Step16.CountPlacement.Strip234

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip234

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input47 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨4, (39/140), (47/168), 0, (24119789/1000000000), (17955285859/10000000000), (-3125000000/11783156343), 2⟩],
   [⟨4, (39/140), (47/168), (1/8), (1482506783/10000000000), (17955285859/10000000000), (-2304687500/11783156343), 2⟩],
   (-231003039316898877229596567447652098393/353388694317045236855000000000000000000)⟩

theorem checked47 : input47.check 16 strip234Cell47 strip234Box4.domain := by decide +kernel

def input48 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨4, (39/140), (67/240), (1/8), (1585204071/10000000000), (17943584431/10000000000), (-2562500000/13457688321), 2⟩],
   [⟨4, (39/140), (67/240), (3/16), (55339631/250000000), (17943584431/10000000000), (-2093750000/13457688321), 2⟩],
   (-34946687348757812500/65508736338054001083)⟩

theorem checked48 : input48.check 16 strip234Cell48 strip234Box4.domain := by decide +kernel

def input49 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨4, (67/240), (47/168), (1/8), (197956719/1250000000), (17955285859/10000000000), (-2304687500/11783156343), 2⟩],
   [⟨4, (67/240), (47/168), (3/16), (552977921/2500000000), (17955285859/10000000000), (-1894531250/11783156343), 2⟩],
   (-66672553281750000000/121061869538314506883)⟩

theorem checked49 : input49.check 16 strip234Cell49 strip234Box4.domain := by decide +kernel

def input50 : CountLeafInput :=
  ⟨(23/32),
   [(5/4)],
   [⟨5, (39/140), (937/3360), (-13/16), (-7555376343/10000000000), (4484429751/2500000000), (-57625000/376692099), 2⟩],
   [⟨5, (39/140), (937/3360), (-25/32), (-3607336699/5000000000), (4484429751/2500000000), (-51062500/376692099), 2⟩],
   (-29026047412444140625/61085122744792221088)⟩

theorem checked50 : input50.check 16 strip234Cell50 strip234Box4.domain := by decide +kernel

def input51 : CountLeafInput :=
  ⟨(23/32),
   [(5/4)],
   [⟨5, (937/3360), (67/240), (-13/16), (-1511990113/2000000000), (17943584431/10000000000), (-2093750000/13457688321), 2⟩],
   [⟨5, (937/3360), (67/240), (-25/32), (-3609880251/5000000000), (17943584431/10000000000), (-265625000/1922526903), 2⟩],
   (-18275573547628312500000/37757762136033825695047)⟩

theorem checked51 : input51.check 16 strip234Cell51 strip234Box4.domain := by decide +kernel

def input52 : CountLeafInput :=
  ⟨(23/32),
   [(5/4)],
   [⟨5, (39/140), (67/240), (-25/32), (-3635473359/5000000000), (17943584431/10000000000), (-265625000/1922526903), 2⟩],
   [⟨5, (39/140), (67/240), (-3/4), (-3464832077/5000000000), (17943584431/10000000000), (-1625000000/13457688321), 2⟩],
   (-27081468047146484375/65508736338054001083)⟩

theorem checked52 : input52.check 16 strip234Cell52 strip234Box4.domain := by decide +kernel

def input53 : CountLeafInput :=
  ⟨(23/32),
   [(5/4)],
   [⟨5, (67/240), (313/1120), (-13/16), (-3782225971/5000000000), (8974720023/5000000000), (-4968750000/31411520077), 2⟩],
   [⟨5, (67/240), (313/1120), (-25/32), (-3612386711/5000000000), (8974720023/5000000000), (-4421875000/31411520077), 2⟩],
   (-63394413226468750000/128630112857754115531)⟩

theorem checked53 : input53.check 16 strip234Cell53 strip234Box4.domain := by decide +kernel

def input54 : CountLeafInput :=
  ⟨(23/32),
   [(5/4)],
   [⟨5, (313/1120), (47/168), (-13/16), (-7568880897/10000000000), (17955285859/10000000000), (-1894531250/11783156343), 2⟩],
   [⟨5, (313/1120), (47/168), (-25/32), (-7229712589/10000000000), (17955285859/10000000000), (-1689453125/11783156343), 2⟩],
   (-29556117169345375000000/58919342367152985757387)⟩

theorem checked54 : input54.check 16 strip234Cell54 strip234Box4.domain := by decide +kernel

def input55 : CountLeafInput :=
  ⟨(23/32),
   [(5/4)],
   [⟨5, (67/240), (47/168), (-25/32), (-7280834483/10000000000), (17955285859/10000000000), (-1689453125/11783156343), 2⟩],
   [⟨5, (67/240), (47/168), (-3/4), (-6940551753/10000000000), (17955285859/10000000000), (-1484375000/11783156343), 2⟩],
   (-20221347297937500000/46885232711370358157)⟩

theorem checked55 : input55.check 16 strip234Cell55 strip234Box4.domain := by decide +kernel

def input56 : CountLeafInput :=
  ⟨(23/32),
   [(5/4)],
   [⟨5, (39/140), (47/168), (-3/4), (-7042483961/10000000000), (17955285859/10000000000), (-1484375000/11783156343), 2⟩],
   [⟨5, (39/140), (47/168), (-1/2), (-859517101/2000000000), (17955285859/10000000000), (1000000000000000000000/75412200612018853050153), 2⟩],
   (2765000000/29139246097)⟩

theorem checked56 : input56.check 16 strip234Cell56 strip234Box4.domain := by decide +kernel

def input57 : CountLeafInput :=
  ⟨(23/32),
   [(7/4)],
   [⟨5, (39/140), (47/168), (-1/2), (-859517101/2000000000), (17955285859/10000000000), (1000000000000000000000/75412200612018853050153), 2⟩],
   [⟨5, (39/140), (47/168), 0, (560544727/5000000000), (17955285859/10000000000), (22000000000000000000000/75412200612018853050153), 3⟩],
   (305305649921622581/874177382910000000)⟩

theorem checked57 : input57.check 16 strip234Cell57 strip234Box4.domain := by decide +kernel

def lookup4 : ℕ → Option (CertifiedRectangle strip234Box4.domain 16)
  | 47 => some ⟨strip234Cell47, input47.certify checked47⟩
  | 48 => some ⟨strip234Cell48, input48.certify checked48⟩
  | 49 => some ⟨strip234Cell49, input49.certify checked49⟩
  | 50 => some ⟨strip234Cell50, input50.certify checked50⟩
  | 51 => some ⟨strip234Cell51, input51.certify checked51⟩
  | 52 => some ⟨strip234Cell52, input52.certify checked52⟩
  | 53 => some ⟨strip234Cell53, input53.certify checked53⟩
  | 54 => some ⟨strip234Cell54, input54.certify checked54⟩
  | 55 => some ⟨strip234Cell55, input55.certify checked55⟩
  | 56 => some ⟨strip234Cell56, input56.certify checked56⟩
  | 57 => some ⟨strip234Cell57, input57.certify checked57⟩
  | _ => none

theorem covers4 : strip234Box4.checkLeaves lookup4 := by decide +kernel

end Sharp.Step16.Leaves.Strip234

module

public import Step15.CountPlacement.Strip277

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip277

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(53/64),
   [(5/4)],
   [⟨5, (277/840), (139/420), (-1/2), (-1226660217/2500000000), (4556138399/2500000000), (-2031250000000000000000/7973242197190406150581), 2⟩],
   [⟨5, (277/840), (139/420), (-1/4), (-2997131/12500000), (4556138399/2500000000), (-937500000000000000000/7973242197190406150581), 2⟩],
   (-43961368912323870844300863629149308081/130528158014557673034200000000000000000)⟩

theorem checked4 : input4.check 15 strip277Cell4 strip277Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (277/840), (139/420), (-1/4), (-2997131/12500000), (4556138399/2500000000), (-937500000000000000000/7973242197190406150581), 2⟩],
   [⟨5, (277/840), (139/420), 0, (75963091/5000000000), (4556138399/2500000000), (15625000000000000000/797324219888689504683), 2⟩],
   (7540155000000/73316708562119)⟩

theorem checked5 : input5.check 15 strip277Cell5 strip277Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (277/840), (139/420), 0, (75963091/5000000000), (4556138399/2500000000), (15625000000000000000/797324219888689504683), 2⟩],
   [⟨5, (277/840), (139/420), (1/8), (713440033/5000000000), (4556138399/2500000000), (7812500000000000000/88591579987632167187), 2⟩],
   (25133850000000/73316708562119)⟩

theorem checked6 : input6.check 15 strip277Cell6 strip277Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (277/840), (37/112), (1/8), (61022839/400000000), (9108127573/5000000000), (185546875000000000000/1992402906573627645741), 2⟩],
   [⟨5, (277/840), (37/112), (3/16), (3375867/15625000), (9108127573/5000000000), (253906250000000000000/1992402906573627645741), 2⟩],
   (34180835803389645111/91645885702648750000)⟩

theorem checked7 : input7.check 15 strip277Cell7 strip277Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (37/112), (139/420), (1/8), (1515714179/10000000000), (4556138399/2500000000), (7812500000000000000/88591579987632167187), 2⟩],
   [⟨5, (37/112), (139/420), (3/16), (67208721/312500000), (4556138399/2500000000), (97656250000000000000/797324219888689504683), 2⟩],
   (34215050854243889/91863610410156250)⟩

theorem checked8 : input8.check 15 strip277Cell8 strip277Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip277Box1.domain 15)
  | 4 => some ⟨strip277Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip277Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip277Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip277Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip277Cell8, input8.certify checked8⟩
  | _ => none

theorem covers1 : strip277Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip277

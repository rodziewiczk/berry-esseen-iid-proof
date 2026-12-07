module

public import Eighteen.CountPlacement.Strip254

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip254

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨5, (127/420), (17/56), 0, (84513167/10000000000), (19507651561/10000000000), (-32500000000000000000000/136553560899198591676311), 2⟩],
   [⟨5, (127/420), (17/56), (1/8), (1330870241/10000000000), (19507651561/10000000000), (-23750000000000000000000/136553560899198591676311), 2⟩],
   (-60644023308667073438396273300161627873/100415008482469258806400000000000000000)⟩

theorem checked5 : input5.check 18 strip254Cell5 strip254Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨5, (127/420), (509/1680), (1/8), (288968427/2000000000), (779873747/400000000), (-5750000000000000000000/34119476425489794067323), 2⟩],
   [⟨5, (127/420), (509/1680), (3/16), (2074446697/10000000000), (779873747/400000000), (-4656250000000000000000/34119476425489794067323), 2⟩],
   (-6591847948686000000000/13534395506517462204289)⟩

theorem checked6 : input6.check 18 strip254Cell6 strip254Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨5, (509/1680), (17/56), (1/8), (1443592849/10000000000), (19507651561/10000000000), (-23750000000000000000000/136553560899198591676311), 2⟩],
   [⟨5, (509/1680), (17/56), (3/16), (2073115983/10000000000), (19507651561/10000000000), (-19375000000000000000000/136553560899198591676311), 2⟩],
   (-254430468606125000000/502634144144897464373)⟩

theorem checked7 : input7.check 18 strip254Cell7 strip254Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨6, (127/420), (17/56), (-13/16), (-989175233/1250000000), (19507651561/10000000000), (-19375000000000000000000/136553560899198591676311), 2⟩],
   [⟨6, (127/420), (17/56), (-3/4), (-7240876621/10000000000), (19507651561/10000000000), (-5000000000000000000000/45517853633066197225437), 2⟩],
   (-11572468428199218750/31379690150771643377)⟩

theorem checked8 : input8.check 18 strip254Cell8 strip254Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(61/64),
   [0],
   [⟨5, (127/420), (17/56), (1/4), (1295595193/5000000000), (19507651561/10000000000), (-5000000000000000000000/45517853633066197225437), 2⟩],
   [⟨5, (127/420), (17/56), (1/2), (5133355767/10000000000), (19507651561/10000000000), (3814697265625000/208364198194777317), 2⟩],
   (1117060000000/9494786779883)⟩

theorem checked9 : input9.check 18 strip254Cell9 strip254Box1.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(3/4),
   [(7/4)],
   [⟨6, (127/420), (17/56), (-1/2), (-4533955519/10000000000), (19507651561/10000000000), (3814697265625000/208364198194777317), 2⟩],
   [⟨6, (127/420), (17/56), 0, (81455483/1000000000), (19507651561/10000000000), (19073486328125000/69454732731592439), 3⟩],
   (30079647165975176147/94947867798830000000)⟩

theorem checked10 : input10.check 18 strip254Cell10 strip254Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip254Box1.domain 18)
  | 5 => some ⟨strip254Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip254Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip254Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip254Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip254Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip254Cell10, input10.certify checked10⟩
  | _ => none

theorem covers1 : strip254Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip254

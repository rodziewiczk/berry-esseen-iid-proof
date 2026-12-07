module

public import Eighteen.CountPlacement.Strip251

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip251

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨5, (251/840), (3/10), 0, (93201501/10000000000), (1215138881/625000000), (-2000000000000000000000/9721111045583494142793), 2⟩],
   [⟨5, (251/840), (3/10), (1/8), (671353813/5000000000), (1215138881/625000000), (-1375000000000000000000/9721111045583494142793), 2⟩],
   (-154434784848783138485160581607905529/317677643566590393520000000000000000)⟩

theorem checked5 : input5.check 18 strip251Cell5 strip251Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨5, (251/840), (503/1680), (1/8), (1457310291/10000000000), (19431180891/10000000000), (-9250000000000000000000/68009133116077177722957), 2⟩],
   [⟨5, (251/840), (503/1680), (3/16), (130464957/625000000), (19431180891/10000000000), (-7062500000000000000000/68009133116077177722957), 2⟩],
   (-19694755623690000000000/53282611339879031115403)⟩

theorem checked6 : input6.check 18 strip251Cell6 strip251Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨5, (503/1680), (3/10), (1/8), (727317977/5000000000), (1215138881/625000000), (-1375000000000000000000/9721111045583494142793), 2⟩],
   [⟨5, (503/1680), (3/10), (3/16), (2084673349/10000000000), (1215138881/625000000), (-1062500000000000000000/9721111045583494142793), 2⟩],
   (-562960378603125000/1445637522439736941)⟩

theorem checked7 : input7.check 18 strip251Cell7 strip251Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(15/16),
   [0, (14893/8192)],
   [⟨5, (251/840), (3/10), (3/16), (1972058599/10000000000), (1215138881/625000000), (-1062500000000000000000/9721111045583494142793), 2⟩],
   [⟨5, (251/840), (3/10), (1/4), (2603624529/10000000000), (1215138881/625000000), (-250000000000000000000/3240370348527831380931), 2⟩],
   (-989310439567968750/3970970544582379919)⟩

theorem checked8 : input8.check 18 strip251Cell8 strip251Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(15/16),
   [0],
   [⟨5, (251/840), (3/10), (1/4), (2603624529/10000000000), (1215138881/625000000), (-250000000000000000000/3240370348527831380931), 2⟩],
   [⟨5, (251/840), (3/10), (1/2), (2569520931/5000000000), (1215138881/625000000), (2500000000000000000/48605555238535528871), 2⟩],
   (170910180000000/676712561730239)⟩

theorem checked9 : input9.check 18 strip251Cell9 strip251Box1.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(3/4),
   [(3/2)],
   [⟨6, (251/840), (3/10), (-1/2), (-1108537087/2500000000), (1215138881/625000000), (2500000000000000000/48605555238535528871), 2⟩],
   [⟨6, (251/840), (3/10), 0, (191204589/2000000000), (1215138881/625000000), (15000000000000000000/48605555238535528871), 3⟩],
   (26852221606140754047/84589070216279875000)⟩

theorem checked10 : input10.check 18 strip251Cell10 strip251Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip251Box1.domain 18)
  | 5 => some ⟨strip251Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip251Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip251Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip251Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip251Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip251Cell10, input10.certify checked10⟩
  | _ => none

theorem covers1 : strip251Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip251

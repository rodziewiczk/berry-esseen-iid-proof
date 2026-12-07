module

public import Eighteen.CountPlacement.Strip246

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip246

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (41/140), (247/840), (-1/2), (-4730072907/10000000000), (19330041651/10000000000), (-1850000000000000000000/4510343051226363954561), 3⟩],
   [⟨5, (41/140), (247/840), 0, (31654799/2500000000), (19330041651/10000000000), (-2050000000000000000000/13531029153679091863683), 2⟩],
   (-79416093326568029647703560057201856267/150434354081363382195000000000000000000)⟩

theorem checked4 : input4.check 18 strip246Cell4 strip246Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (41/140), (247/840), 0, (31654799/2500000000), (19330041651/10000000000), (-2050000000000000000000/13531029153679091863683), 2⟩],
   [⟨5, (41/140), (247/840), (1/8), (690858007/5000000000), (19330041651/10000000000), (-1175000000000000000000/13531029153679091863683), 2⟩],
   (-210087829656250000/733826117470065279)⟩

theorem checked5 : input5.check 18 strip246Cell5 strip246Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (41/140), (493/1680), (1/8), (1497460759/10000000000), (19318606211/10000000000), (-11000000000000000000000/135230243458472371971783), 2⟩],
   [⟨5, (41/140), (493/1680), (3/16), (133037179/625000000), (19318606211/10000000000), (-6625000000000000000000/135230243458472371971783), 2⟩],
   (-3620347255000000000/21844174825325561907)⟩

theorem checked6 : input6.check 18 strip246Cell6 strip246Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (493/1680), (247/840), (1/8), (373083129/2500000000), (19330041651/10000000000), (-1175000000000000000000/13531029153679091863683), 2⟩],
   [⟨5, (493/1680), (247/840), (3/16), (1061679527/5000000000), (19330041651/10000000000), (-737500000000000000000/13531029153679091863683), 2⟩],
   (-2426773086525375000000/13012983015406817293433)⟩

theorem checked7 : input7.check 18 strip246Cell7 strip246Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (41/140), (247/840), (3/16), (1006120517/5000000000), (19330041651/10000000000), (-737500000000000000000/13531029153679091863683), 2⟩],
   [⟨5, (41/140), (247/840), (1/4), (2643878111/10000000000), (19330041651/10000000000), (-100000000000000000000/4510343051226363954561), 2⟩],
   (-424432707535156250/10028956938757558813)⟩

theorem checked8 : input8.check 18 strip246Cell8 strip246Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(29/32),
   [0],
   [⟨5, (41/140), (247/840), (1/4), (2643878111/10000000000), (19330041651/10000000000), (-100000000000000000000/4510343051226363954561), 2⟩],
   [⟨5, (41/140), (247/840), (1/2), (5168355443/10000000000), (19330041651/10000000000), (181250000000000000000/1691378644581516204853), 2⟩],
   (7387666827062793509/23089288712737500000)⟩

theorem checked9 : input9.check 18 strip246Cell9 strip246Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip246Box1.domain 18)
  | 4 => some ⟨strip246Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip246Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip246Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip246Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip246Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip246Cell9, input9.certify checked9⟩
  | _ => none

theorem covers1 : strip246Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip246

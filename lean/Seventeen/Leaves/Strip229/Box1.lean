module

public import Seventeen.CountPlacement.Strip229

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip229

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input6 : CountLeafInput :=
  ⟨(49/64),
   [(5/4)],
   [⟨5, (229/840), (153/560), (-3/4), (-69910249/100000000), (4593242371/2500000000), (-27625000000000000000000/128610786371372001207203), 2⟩],
   [⟨5, (229/840), (153/560), (-11/16), (-1267992827/2000000000), (4593242371/2500000000), (-23250000000000000000000/128610786371372001207203), 2⟩],
   (-183591830546062551451970719567359770453/284280295009867005551934375000000000000)⟩

theorem checked6 : input6.check 17 strip229Cell6 strip229Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(49/64),
   [(5/4)],
   [⟨5, (153/560), (23/84), (-3/4), (-1399527789/2000000000), (18385439251/10000000000), (-21250000000000000000/96523556061049842417), 2⟩],
   [⟨5, (153/560), (23/84), (-11/16), (-6348421917/10000000000), (18385439251/10000000000), (-17968750000000000000/96523556061049842417), 2⟩],
   (-3511556841087985713962472154398122541/5281690396204283643587500000000000000)⟩

theorem checked7 : input7.check 17 strip229Cell7 strip229Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨5, (229/840), (23/84), (-11/16), (-6453582443/10000000000), (18385439251/10000000000), (-17968750000000000000/96523556061049842417), 2⟩],
   [⟨5, (229/840), (23/84), (-5/8), (-2899768789/5000000000), (18385439251/10000000000), (-14687500000000000000/96523556061049842417), 2⟩],
   (-4446575240631234375000/8544689562613177200487)⟩

theorem checked8 : input8.check 17 strip229Cell8 strip229Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨5, (229/840), (23/84), (-5/8), (-2899768789/5000000000), (18385439251/10000000000), (-14687500000000000000/96523556061049842417), 2⟩],
   [⟨5, (229/840), (23/84), (-1/2), (-560252313/1250000000), (18385439251/10000000000), (-8125000000000000000/96523556061049842417), 2⟩],
   (-49327692415968750000/181801905587514408521)⟩

theorem checked9 : input9.check 17 strip229Cell9 strip229Box1.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(49/64),
   [(3/2)],
   [⟨5, (229/840), (23/84), (-1/2), (-560252313/1250000000), (18385439251/10000000000), (-8125000000000000000/96523556061049842417), 2⟩],
   [⟨5, (229/840), (23/84), (-1/4), (-915201981/5000000000), (18385439251/10000000000), (10000000000000000000000/193047112165439114704989), 2⟩],
   (3386088125000/12980592472367)⟩

theorem checked10 : input10.check 17 strip229Cell10 strip229Box1.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨5, (229/840), (23/84), (-1/4), (-915201981/5000000000), (18385439251/10000000000), (10000000000000000000000/193047112165439114704989), 2⟩],
   [⟨5, (229/840), (23/84), 0, (800919333/10000000000), (18385439251/10000000000), (36250000000000000000000/193047112165439114704989), 3⟩],
   (2414227602855261249/6831890774930000000)⟩

theorem checked11 : input11.check 17 strip229Cell11 strip229Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip229Box1.domain 17)
  | 6 => some ⟨strip229Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip229Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip229Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip229Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip229Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip229Cell11, input11.certify checked11⟩
  | _ => none

theorem covers1 : strip229Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip229

module

public import Step15.CountPlacement.Strip242

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip242

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (121/420), (81/280), (-1/2), (-4603023247/10000000000), (8780649673/5000000000), (-58750000000000000000000/122929095404236004327857), 3⟩],
   [⟨4, (121/420), (81/280), 0, (470699/25000000), (8780649673/5000000000), (-23750000000000000000000/122929095404236004327857), 2⟩],
   (-813872036980208247918290585822158011/1310718236500827236392578125000000000)⟩

theorem checked5 : input5.check 15 strip242Cell5 strip242Box3.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (121/420), (81/280), 0, (470699/25000000), (8780649673/5000000000), (-23750000000000000000000/122929095404236004327857), 2⟩],
   [⟨4, (121/420), (81/280), (1/8), (720511281/5000000000), (8780649673/5000000000), (-15000000000000000000000/122929095404236004327857), 2⟩],
   (-23236529116992187500/61007976098947595003)⟩

theorem checked6 : input6.check 15 strip242Cell6 strip242Box3.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (121/420), (81/280), (1/8), (720511281/5000000000), (8780649673/5000000000), (-15000000000000000000000/122929095404236004327857), 2⟩],
   [⟨4, (121/420), (81/280), (3/16), (2071884029/10000000000), (8780649673/5000000000), (-10625000000000000000000/122929095404236004327857), 2⟩],
   (-176271249410156250000/671087737088423545033)⟩

theorem checked7 : input7.check 15 strip242Cell7 strip242Box3.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(11/16),
   [1],
   [⟨5, (121/420), (81/280), (-13/16), (-191820687/250000000), (8780649673/5000000000), (-10625000000000000000000/122929095404236004327857), 2⟩],
   [⟨5, (121/420), (81/280), (-3/4), (-6962051203/10000000000), (8780649673/5000000000), (-6250000000000000000000/122929095404236004327857), 2⟩],
   (-94363541716992187500/671087737088423545033)⟩

theorem checked8 : input8.check 15 strip242Cell8 strip242Box3.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(11/16),
   [1],
   [⟨5, (121/420), (81/280), (-3/4), (-6962051203/10000000000), (8780649673/5000000000), (-6250000000000000000000/122929095404236004327857), 2⟩],
   [⟨5, (121/420), (81/280), (-1/2), (-2057542019/5000000000), (8780649673/5000000000), (19531250000000000000/213418568457254562339), 2⟩],
   (62834625000000/163845888396047)⟩

theorem checked9 : input9.check 15 strip242Cell9 strip242Box3.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(11/16),
   [(3/2)],
   [⟨5, (121/420), (81/280), (-1/2), (-2057542019/5000000000), (8780649673/5000000000), (19531250000000000000/213418568457254562339), 2⟩],
   [⟨5, (121/420), (81/280), 0, (281585657/2000000000), (8780649673/5000000000), (722656250000000000000/1920767116115291061051), 3⟩],
   (19707854723539591707/51201840123764687500)⟩

theorem checked10 : input10.check 15 strip242Cell10 strip242Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip242Box3.domain 15)
  | 5 => some ⟨strip242Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip242Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip242Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip242Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip242Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip242Cell10, input10.certify checked10⟩
  | _ => none

theorem covers3 : strip242Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip242

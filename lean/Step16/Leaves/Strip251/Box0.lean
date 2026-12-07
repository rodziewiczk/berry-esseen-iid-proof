module

public import Step16.CountPlacement.Strip251

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip251

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨4, (251/840), (3/10), 0, (166564919/5000000000), (916515139/500000000), (-1000000000/2291287847), 3⟩],
   [⟨4, (251/840), (3/10), (1/8), (1557034439/10000000000), (916515139/500000000), (-843750000/2291287847), 3⟩],
   (-324200993976647186980125042434850419/284590328854261795312500000000000000)⟩

theorem checked0 : input0.check 16 strip251Cell0 strip251Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨4, (251/840), (503/1680), (1/8), (3235667/19531250), (18319893033/10000000000), (-406250000/1118365563), 3⟩],
   [⟨4, (251/840), (503/1680), (5/32), (393685367/2000000000), (18319893033/10000000000), (-16648437500/48089719209), 2⟩],
   (-4856027310391713750000/4353351413346593646263)⟩

theorem checked1 : input1.check 16 strip251Cell1 strip251Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨4, (251/840), (67/224), (5/32), (252339357/1250000000), (18314674333/10000000000), (-3671875000/10683560027), 3⟩],
   [⟨4, (251/840), (67/224), (3/16), (233268039/1000000000), (18314674333/10000000000), (-10468750000/32050680081), 3⟩],
   (-258192499920019765625/241657284372427859302)⟩

theorem checked2 : input2.check 16 strip251Cell2 strip251Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨4, (67/224), (503/1680), (5/32), (1010795329/5000000000), (18319893033/10000000000), (-16648437500/48089719209), 2⟩],
   [⟨4, (67/224), (503/1680), (3/16), (1167775769/5000000000), (18319893033/10000000000), (-15828125000/48089719209), 3⟩],
   (-121231413145500000/112758815563109309)⟩

theorem checked3 : input3.check 16 strip251Cell3 strip251Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨4, (503/1680), (3/10), (1/8), (1662536663/10000000000), (916515139/500000000), (-843750000/2291287847), 3⟩],
   [⟨4, (503/1680), (3/10), (3/16), (2287863729/10000000000), (916515139/500000000), (-765625000/2291287847), 2⟩],
   (-14867665557341500000/13858274009565245799)⟩

theorem checked4 : input4.check 16 strip251Cell4 strip251Box0.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(51/64),
   [(5/4)],
   [⟨5, (251/840), (503/1680), (-13/16), (-3884361907/5000000000), (18319893033/10000000000), (-15828125000/48089719209), 3⟩],
   [⟨5, (251/840), (503/1680), (-3/4), (-3575176851/5000000000), (18319893033/10000000000), (-14187500000/48089719209), 2⟩],
   (-4179529583321557500000/4353351413346593646263)⟩

theorem checked5 : input5.check 16 strip251Cell5 strip251Box0.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(51/64),
   [(5/4)],
   [⟨5, (503/1680), (3/10), (-13/16), (-485585673/625000000), (916515139/500000000), (-765625000/2291287847), 2⟩],
   [⟨5, (503/1680), (3/10), (-3/4), (-1430540387/2000000000), (916515139/500000000), (-687500000/2291287847), 2⟩],
   (-313906733555500000/322285442082912693)⟩

theorem checked6 : input6.check 16 strip251Cell6 strip251Box0.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨5, (251/840), (3/10), (-3/4), (-1450100411/2000000000), (916515139/500000000), (-687500000/2291287847), 2⟩],
   [⟨5, (251/840), (3/10), (-1/2), (-1181409731/2500000000), (916515139/500000000), (-375000000/2291287847), 2⟩],
   (-2656619903246701221923909/4119783808175980275000000)⟩

theorem checked7 : input7.check 16 strip251Cell7 strip251Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip251Box0.domain 16)
  | 0 => some ⟨strip251Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip251Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip251Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip251Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip251Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip251Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip251Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip251Cell7, input7.certify checked7⟩
  | _ => none

theorem covers0 : strip251Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip251

module

public import Eighteen.CountPlacement.Strip273

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip273

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨5, (13/40), (137/420), 0, (216545721/10000000000), (9945130077/5000000000), (-500000000000000000000/1141244435028334764267), 3⟩],
   [⟨5, (13/40), (137/420), (1/8), (1446696039/10000000000), (9945130077/5000000000), (-26125000000000000000000/69615910536728420620287), 3⟩],
   (-2507494281223976495701640616009/2064223600660000000000000000000)⟩

theorem checked0 : input0.check 18 strip273Cell0 strip273Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨5, (13/40), (547/1680), (1/8), (311510883/2000000000), (19880879313/10000000000), (-804687500000000000000/2174471174523009481749), 3⟩],
   [⟨5, (13/40), (547/1680), (3/16), (2185365271/10000000000), (19880879313/10000000000), (-736328125000000000000/2174471174523009481749), 2⟩],
   (-25404652127000000000/22490621156116168497)⟩

theorem checked1 : input1.check 18 strip273Cell1 strip273Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨5, (547/1680), (137/420), (1/8), (782439163/5000000000), (9945130077/5000000000), (-26125000000000000000000/69615910536728420620287), 3⟩],
   [⟨5, (547/1680), (137/420), (3/16), (2192679813/10000000000), (9945130077/5000000000), (-23937500000000000000000/69615910536728420620287), 2⟩],
   (-169362125156250000/148059383245630211)⟩

theorem checked2 : input2.check 18 strip273Cell2 strip273Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(27/32),
   [1],
   [⟨6, (13/40), (137/420), (-13/16), (-400641141/500000000), (9945130077/5000000000), (-23937500000000000000000/69615910536728420620287), 2⟩],
   [⟨6, (13/40), (137/420), (-3/4), (-7405897591/10000000000), (9945130077/5000000000), (-7250000000000000000000/23205303512242806873429), 2⟩],
   (-2220749796875000/2152262737228149)⟩

theorem checked3 : input3.check 18 strip273Cell3 strip273Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(27/32),
   [1],
   [⟨6, (13/40), (137/420), (-3/4), (-7405897591/10000000000), (9945130077/5000000000), (-7250000000000000000000/23205303512242806873429), 2⟩],
   [⟨6, (13/40), (137/420), (-1/2), (-2461959399/5000000000), (9945130077/5000000000), (-13000000000000000000000/69615910536728420620287), 2⟩],
   (-62364875000000/102488701772769)⟩

theorem checked4 : input4.check 18 strip273Cell4 strip273Box0.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨6, (13/40), (137/420), (-1/2), (-2461959399/5000000000), (9945130077/5000000000), (-13000000000000000000000/69615910536728420620287), 2⟩],
   [⟨6, (13/40), (137/420), 0, (177181563/10000000000), (9945130077/5000000000), (112500000000000000000/1740397763789851791317), 2⟩],
   (79790000000/273999287133)⟩

theorem checked5 : input5.check 18 strip273Cell5 strip273Box0.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨6, (13/40), (137/420), 0, (177181563/10000000000), (9945130077/5000000000), (112500000000000000000/1740397763789851791317), 2⟩],
   [⟨6, (13/40), (137/420), (1/4), (2714963571/10000000000), (9945130077/5000000000), (331250000000000000000/1740397763789851791317), 2⟩],
   (638320000000/821997861399)⟩

theorem checked6 : input6.check 18 strip273Cell6 strip273Box0.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(27/32),
   [0],
   [⟨6, (13/40), (137/420), (1/4), (2714963571/10000000000), (9945130077/5000000000), (331250000000000000000/1740397763789851791317), 2⟩],
   [⟨6, (13/40), (137/420), (1/2), (2596416923/5000000000), (9945130077/5000000000), (50000000000000000000/158217978526350162847), 3⟩],
   (808543246417210423/684998217832500000)⟩

theorem checked7 : input7.check 18 strip273Cell7 strip273Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip273Box0.domain 18)
  | 0 => some ⟨strip273Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip273Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip273Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip273Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip273Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip273Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip273Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip273Cell7, input7.certify checked7⟩
  | _ => none

theorem covers0 : strip273Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip273

module

public import Step16.CountPlacement.Strip233

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip233

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(15/16),
   [(3/2)],
   [⟨4, (233/840), (39/140), (-3/8), (-3340277159/10000000000), (8965921877/5000000000), (-7281250000/15690363283), 3⟩],
   [⟨4, (233/840), (39/140), (-5/16), (-1381294599/5000000000), (8965921877/5000000000), (-6734375000/15690363283), 3⟩],
   (-1025965240444170035864606919136329269/764230459937757037920000000000000000)⟩

theorem checked0 : input0.check 16 strip233Cell0 strip233Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨4, (233/840), (39/140), (-5/16), (-1381294599/5000000000), (8965921877/5000000000), (-6734375000/15690363283), 3⟩],
   [⟨4, (233/840), (39/140), (-1/4), (-2176195189/10000000000), (8965921877/5000000000), (-6187500000/15690363283), 3⟩],
   (-1381352952391956250000/1112910607284358686471)⟩

theorem checked1 : input1.check 16 strip233Cell1 strip233Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨4, (233/840), (39/140), (-1/4), (-2176195189/10000000000), (8965921877/5000000000), (-6187500000/15690363283), 3⟩],
   [⟨4, (233/840), (39/140), 0, (121778709/5000000000), (8965921877/5000000000), (-4000000000/15690363283), 2⟩],
   (-893420699096800000000/1112910607284358686471)⟩

theorem checked2 : input2.check 16 strip233Cell2 strip233Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨4, (233/840), (39/140), 0, (121778709/5000000000), (8965921877/5000000000), (-4000000000/15690363283), 2⟩],
   [⟨4, (233/840), (39/140), (1/16), (862434611/10000000000), (8965921877/5000000000), (-3453125000/15690363283), 2⟩],
   (-803660894591800000000/1112910607284358686471)⟩

theorem checked3 : input3.check 16 strip233Cell3 strip233Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨4, (233/840), (467/1680), (1/16), (120536863/1250000000), (17920063751/10000000000), (-20218750000/94080334677), 2⟩],
   [⟨4, (233/840), (467/1680), (3/32), (255221349/2000000000), (17920063751/10000000000), (-18578125000/94080334677), 2⟩],
   (-177573733699716804171823731/253913360499644071685120000)⟩

theorem checked4 : input4.check 16 strip233Cell4 strip233Box0.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨4, (467/1680), (39/140), (1/16), (962521559/10000000000), (8965921877/5000000000), (-3453125000/15690363283), 2⟩],
   [⟨4, (467/1680), (39/140), (3/32), (6371007/50000000), (8965921877/5000000000), (-3179687500/15690363283), 2⟩],
   (-46045298681904522450969407/66037341032308433557200000)⟩

theorem checked5 : input5.check 16 strip233Cell5 strip233Box0.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨4, (890663241383921/3200000000000000), (39/140), (3/32), (53377483/400000000), (8965921877/5000000000), (-3179687500/15690363283), 2⟩],
   [⟨4, (890663241383921/3200000000000000), (39/140), (7/64), (745410533/5000000000), (8965921877/5000000000), (-3042968750/15690363283), 2⟩],
   (-5244500616303604691493698655264849299783040707471/7493120484632198285207701031305403467858439962500)⟩

theorem checked6 : input6.check 16 strip233Cell6 strip233Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip233Box0.domain 16)
  | 0 => some ⟨strip233Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip233Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip233Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip233Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip233Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip233Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip233Cell6, input6.certify checked6⟩
  | _ => none

theorem covers0 : strip233Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip233

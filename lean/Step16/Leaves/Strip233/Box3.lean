module

public import Step16.CountPlacement.Strip233

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip233

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input15 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨4, (233/840), (39/140), 0, (121778709/5000000000), (8965921877/5000000000), (-4000000000/15690363283), 2⟩],
   [⟨4, (233/840), (39/140), (1/8), (1486076789/10000000000), (8965921877/5000000000), (-2906250000/15690363283), 2⟩],
   (-120994061343755393925021903107947433/196454073460764307525000000000000000)⟩

theorem checked15 : input15.check 16 strip233Cell15 strip233Box3.domain := by decide +kernel

def input16 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨4, (233/840), (467/1680), (1/8), (397248541/2500000000), (17920063751/10000000000), (-16937500000/94080334677), 2⟩],
   [⟨4, (233/840), (467/1680), (5/32), (1902865411/10000000000), (17920063751/10000000000), (-15296875000/94080334677), 2⟩],
   (-6899161171133355468750/12353748647025690257491)⟩

theorem checked16 : input16.check 16 strip233Cell16 strip233Box3.domain := by decide +kernel

def input17 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨4, (233/840), (311/1120), (5/32), (390931647/2000000000), (17914158977/10000000000), (-626953125/3918722276), 2⟩],
   [⟨4, (233/840), (311/1120), (3/16), (453929941/2000000000), (17914158977/10000000000), (-279296875/1959361138), 2⟩],
   (-10943172911091476562500/21941870119712870435673)⟩

theorem checked17 : input17.check 16 strip233Cell17 strip233Box3.domain := by decide +kernel

def input18 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨4, (311/1120), (467/1680), (5/32), (19535597/100000000), (17920063751/10000000000), (-15296875000/94080334677), 2⟩],
   [⟨4, (311/1120), (467/1680), (3/16), (453705601/2000000000), (17920063751/10000000000), (-13656250000/94080334677), 2⟩],
   (-11153734859744039062500/21976729329800515043339)⟩

theorem checked18 : input18.check 16 strip233Cell18 strip233Box3.domain := by decide +kernel

def input19 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨4, (467/1680), (39/140), (1/8), (793491951/5000000000), (8965921877/5000000000), (-2906250000/15690363283), 2⟩],
   [⟨4, (467/1680), (39/140), (5/32), (1900777653/10000000000), (8965921877/5000000000), (-2632812500/15690363283), 2⟩],
   (-203597354283125000/353642207066288069)⟩

theorem checked19 : input19.check 16 strip233Cell19 strip233Box3.domain := by decide +kernel

def input20 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨4, (467/1680), (187/672), (5/32), (976259647/5000000000), (17925958673/10000000000), (-3886718750/23527820757), 2⟩],
   [⟨4, (467/1680), (187/672), (3/16), (2267464667/10000000000), (17925958673/10000000000), (-3476562500/23527820757), 2⟩],
   (-45457211342860406250000/88046299933689572199311)⟩

theorem checked20 : input20.check 16 strip233Cell20 strip233Box3.domain := by decide +kernel

def input21 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨4, (187/672), (39/140), (5/32), (975768447/5000000000), (8965921877/5000000000), (-2632812500/15690363283), 2⟩],
   [⟨4, (187/672), (39/140), (3/16), (2266459573/10000000000), (8965921877/5000000000), (-2359375000/15690363283), 2⟩],
   (-312913658862500/595999850410459)⟩

theorem checked21 : input21.check 16 strip233Cell21 strip233Box3.domain := by decide +kernel

def input22 : CountLeafInput :=
  ⟨(23/32),
   [(5/4)],
   [⟨5, (233/840), (467/1680), (-13/16), (-7592810967/10000000000), (17920063751/10000000000), (-13656250000/94080334677), 2⟩],
   [⟨5, (233/840), (467/1680), (-3/4), (-6906979171/10000000000), (17920063751/10000000000), (-10375000000/94080334677), 2⟩],
   (-4630873413269742187500/12353748647025690257491)⟩

theorem checked22 : input22.check 16 strip233Cell22 strip233Box3.domain := by decide +kernel

def input23 : CountLeafInput :=
  ⟨(23/32),
   [(5/4)],
   [⟨5, (467/1680), (39/140), (-13/16), (-1900564381/2500000000), (8965921877/5000000000), (-2359375000/15690363283), 2⟩],
   [⟨5, (467/1680), (39/140), (-3/4), (-1729618617/2500000000), (8965921877/5000000000), (-1812500000/15690363283), 2⟩],
   (-12363105960276250000/31474156428899638141)⟩

theorem checked23 : input23.check 16 strip233Cell23 strip233Box3.domain := by decide +kernel

def input24 : CountLeafInput :=
  ⟨(23/32),
   [(5/4)],
   [⟨5, (233/840), (39/140), (-3/4), (-7020645247/10000000000), (8965921877/5000000000), (-1812500000/15690363283), 2⟩],
   [⟨5, (233/840), (39/140), (-1/2), (-1065415073/2500000000), (8965921877/5000000000), (1000000000000000000000/41840968764010460242191), 2⟩],
   (829816000000/6030430726787)⟩

theorem checked24 : input24.check 16 strip233Cell24 strip233Box3.domain := by decide +kernel

def input25 : CountLeafInput :=
  ⟨(23/32),
   [(7/4)],
   [⟨5, (233/840), (39/140), (-1/2), (-1065415073/2500000000), (8965921877/5000000000), (1000000000000000000000/41840968764010460242191), 2⟩],
   [⟨5, (233/840), (39/140), 0, (586165879/5000000000), (8965921877/5000000000), (38000000000000000000000/125522906292031380726573), 3⟩],
   (132172567463659107/376901920424187500)⟩

theorem checked25 : input25.check 16 strip233Cell25 strip233Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip233Box3.domain 16)
  | 15 => some ⟨strip233Cell15, input15.certify checked15⟩
  | 16 => some ⟨strip233Cell16, input16.certify checked16⟩
  | 17 => some ⟨strip233Cell17, input17.certify checked17⟩
  | 18 => some ⟨strip233Cell18, input18.certify checked18⟩
  | 19 => some ⟨strip233Cell19, input19.certify checked19⟩
  | 20 => some ⟨strip233Cell20, input20.certify checked20⟩
  | 21 => some ⟨strip233Cell21, input21.certify checked21⟩
  | 22 => some ⟨strip233Cell22, input22.certify checked22⟩
  | 23 => some ⟨strip233Cell23, input23.certify checked23⟩
  | 24 => some ⟨strip233Cell24, input24.certify checked24⟩
  | 25 => some ⟨strip233Cell25, input25.certify checked25⟩
  | _ => none

theorem covers3 : strip233Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step16.Leaves.Strip233

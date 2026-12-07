module

public import Step16.CountPlacement.Strip233

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip233

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input10 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨4, (233/840), (39/140), 0, (121778709/5000000000), (8965921877/5000000000), (-4000000000/15690363283), 2⟩],
   [⟨4, (233/840), (39/140), (1/8), (1486076789/10000000000), (8965921877/5000000000), (-2906250000/15690363283), 2⟩],
   (-33093226973073383370143204915331340511/52735422832650979180312500000000000000)⟩

theorem checked10 : input10.check 16 strip233Cell10 strip233Box2.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨4, (233/840), (39/140), (1/8), (1486076789/10000000000), (8965921877/5000000000), (-2906250000/15690363283), 2⟩],
   [⟨4, (233/840), (39/140), (3/16), (2113757737/10000000000), (8965921877/5000000000), (-2359375000/15690363283), 2⟩],
   (-170226238297759765625/337506706128966266754)⟩

theorem checked11 : input11.check 16 strip233Cell11 strip233Box2.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(23/32),
   [1],
   [⟨5, (233/840), (39/140), (-13/16), (-481597489/625000000), (8965921877/5000000000), (-2359375000/15690363283), 2⟩],
   [⟨5, (233/840), (39/140), (-3/4), (-7020645247/10000000000), (8965921877/5000000000), (-1812500000/15690363283), 2⟩],
   (-128533108893013671875/337506706128966266754)⟩

theorem checked12 : input12.check 16 strip233Cell12 strip233Box2.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(23/32),
   [1],
   [⟨5, (233/840), (39/140), (-3/4), (-7020645247/10000000000), (8965921877/5000000000), (-1812500000/15690363283), 2⟩],
   [⟨5, (233/840), (39/140), (-1/2), (-1065415073/2500000000), (8965921877/5000000000), (1000000000000000000000/41840968764010460242191), 2⟩],
   (829816000000/6030430726787)⟩

theorem checked13 : input13.check 16 strip233Cell13 strip233Box2.domain := by decide +kernel

def input14 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨5, (233/840), (39/140), (-1/2), (-1065415073/2500000000), (8965921877/5000000000), (1000000000000000000000/41840968764010460242191), 2⟩],
   [⟨5, (233/840), (39/140), 0, (586165879/5000000000), (8965921877/5000000000), (38000000000000000000000/125522906292031380726573), 3⟩],
   (821011266390297213/2355637002651171875)⟩

theorem checked14 : input14.check 16 strip233Cell14 strip233Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip233Box2.domain 16)
  | 10 => some ⟨strip233Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip233Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip233Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip233Cell13, input13.certify checked13⟩
  | 14 => some ⟨strip233Cell14, input14.certify checked14⟩
  | _ => none

theorem covers2 : strip233Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip233

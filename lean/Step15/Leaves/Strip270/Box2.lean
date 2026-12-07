module

public import Step15.CountPlacement.Strip270

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip270

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input10 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨5, (9/28), (271/840), (-5/8), (-1524416811/2500000000), (18105358229/10000000000), (-32500000000000000000000/126737507597498371982457), 2⟩],
   [⟨5, (9/28), (271/840), (-1/2), (-1209465211/2500000000), (18105358229/10000000000), (-23750000000000000000000/126737507597498371982457), 2⟩],
   (-32089871787536868423806244189921057/57658090366697120959472656250000000)⟩

theorem checked10 : input10.check 15 strip270Cell10 strip270Box2.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨5, (9/28), (271/840), (-1/2), (-1209465211/2500000000), (18105358229/10000000000), (-23750000000000000000000/126737507597498371982457), 2⟩],
   [⟨5, (9/28), (271/840), (-3/8), (-3561655941/10000000000), (18105358229/10000000000), (-5000000000000000000000/42245835865832790660819), 2⟩],
   (-84875523906250000/248597408570517271)⟩

theorem checked11 : input11.check 15 strip270Cell11 strip270Box2.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨5, (9/28), (271/840), (-3/8), (-3561655941/10000000000), (18105358229/10000000000), (-5000000000000000000000/42245835865832790660819), 2⟩],
   [⟨5, (9/28), (271/840), (-5/16), (-2919250931/10000000000), (18105358229/10000000000), (-10625000000000000000000/126737507597498371982457), 2⟩],
   (-1111359571875000000/4723350762839828149)⟩

theorem checked12 : input12.check 15 strip270Cell12 strip270Box2.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (9/28), (271/840), (-5/16), (-2919250931/10000000000), (18105358229/10000000000), (-10625000000000000000000/126737507597498371982457), 2⟩],
   [⟨5, (9/28), (271/840), (-1/4), (-284373037/1250000000), (18105358229/10000000000), (-6250000000000000000000/126737507597498371982457), 2⟩],
   (-594812267656250000/4723350762839828149)⟩

theorem checked13 : input13.check 15 strip270Cell13 strip270Box2.domain := by decide +kernel

def input14 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (9/28), (271/840), (-1/4), (-284373037/1250000000), (18105358229/10000000000), (-6250000000000000000000/126737507597498371982457), 2⟩],
   [⟨5, (9/28), (271/840), 0, (9534161/312500000), (18105358229/10000000000), (19531250000000000000/220030395181670102239), 2⟩],
   (69816250000/199653139107)⟩

theorem checked14 : input14.check 15 strip270Cell14 strip270Box2.domain := by decide +kernel

def input15 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (9/28), (271/840), 0, (9534161/312500000), (18105358229/10000000000), (19531250000000000000/220030395181670102239), 2⟩],
   [⟨5, (9/28), (271/840), (1/8), (1585335911/10000000000), (18105358229/10000000000), (312500000000000000000/1980273556635030920151), 2⟩],
   (1989795386172744829/5254029976500000000)⟩

theorem checked15 : input15.check 15 strip270Cell15 strip270Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip270Box2.domain 15)
  | 10 => some ⟨strip270Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip270Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip270Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip270Cell13, input13.certify checked13⟩
  | 14 => some ⟨strip270Cell14, input14.certify checked14⟩
  | 15 => some ⟨strip270Cell15, input15.certify checked15⟩
  | _ => none

theorem covers2 : strip270Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip270

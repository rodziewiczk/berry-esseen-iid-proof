module

public import Step15.CountPlacement.Strip220

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip220

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input23 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨4, (11/42), (221/840), 0, (17875551/312500000), (8526637683/5000000000), (19531250000000000000/621733997711245106163), 2⟩],
   [⟨4, (11/42), (221/840), (1/8), (1853757619/10000000000), (8526637683/5000000000), (195312500000000000000/1865201993133735318489), 2⟩],
   (15708656250/34074508607)⟩

theorem checked23 : input23.check 15 strip220Cell23 strip220Box2.domain := by decide +kernel

def input24 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨4, (11/42), (221/840), (1/8), (1853757619/10000000000), (8526637683/5000000000), (195312500000000000000/1865201993133735318489), 2⟩],
   [⟨4, (11/42), (221/840), (3/16), (62284423/250000000), (8526637683/5000000000), (29296875000000000000/207244665903748368721), 2⟩],
   (227775515625/374819594677)⟩

theorem checked24 : input24.check 15 strip220Cell24 strip220Box2.domain := by decide +kernel

def input25 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨4, (11/42), (21/80), (3/16), (1297605937/5000000000), (4260212913/2500000000), (78125000000000000000/532526614138093820913), 2⟩],
   [⟨4, (11/42), (21/80), (1/4), (3229560389/10000000000), (4260212913/2500000000), (97656250000000000000/532526614138093820913), 2⟩],
   (282755812500/374819594677)⟩

theorem checked25 : input25.check 15 strip220Cell25 strip220Box2.domain := by decide +kernel

def input26 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨4, (21/80), (221/840), (3/16), (2580097629/10000000000), (8526637683/5000000000), (29296875000000000000/207244665903748368721), 2⟩],
   [⟨4, (21/80), (221/840), (1/4), (3214422359/10000000000), (8526637683/5000000000), (332031250000000000000/1865201993133735318489), 2⟩],
   (249343750000/340719500079)⟩

theorem checked26 : input26.check 15 strip220Cell26 strip220Box2.domain := by decide +kernel

def input27 : CountLeafInput :=
  ⟨(39/64),
   [(3/2)],
   [⟨5, (11/42), (221/840), (-3/4), (-5994462739/10000000000), (8526637683/5000000000), (332031250000000000000/1865201993133735318489), 3⟩],
   [⟨5, (11/42), (221/840), (-1/2), (-561220991/2000000000), (8526637683/5000000000), (605468750000000000000/1865201993133735318489), 3⟩],
   (502677000000/374819594677)⟩

theorem checked27 : input27.check 15 strip220Cell27 strip220Box2.domain := by decide +kernel

def input28 : CountLeafInput :=
  ⟨(39/64),
   [(3/2)],
   [⟨5, (11/42), (221/840), (-1/2), (-561220991/2000000000), (8526637683/5000000000), (605468750000000000000/1865201993133735318489), 3⟩],
   [⟨5, (11/42), (221/840), 0, (3052181683/10000000000), (8526637683/5000000000), (1152343750000000000000/1865201993133735318489), 4⟩],
   (10097251019099366157/5997113514832000000)⟩

theorem checked28 : input28.check 15 strip220Cell28 strip220Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip220Box2.domain 15)
  | 23 => some ⟨strip220Cell23, input23.certify checked23⟩
  | 24 => some ⟨strip220Cell24, input24.certify checked24⟩
  | 25 => some ⟨strip220Cell25, input25.certify checked25⟩
  | 26 => some ⟨strip220Cell26, input26.certify checked26⟩
  | 27 => some ⟨strip220Cell27, input27.certify checked27⟩
  | 28 => some ⟨strip220Cell28, input28.certify checked28⟩
  | _ => none

theorem covers2 : strip220Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip220

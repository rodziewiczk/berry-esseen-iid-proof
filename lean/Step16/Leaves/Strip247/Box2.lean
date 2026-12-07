module

public import Step16.CountPlacement.Strip247

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip247

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input12 : CountLeafInput :=
  ⟨(25/32),
   [(5/4)],
   [⟨5, (247/840), (31/105), (-11/16), (-3294975859/5000000000), (3649197719/2000000000), (-5398437500/23947860027), 2⟩],
   [⟨5, (247/840), (31/105), (-5/8), (-5948328061/10000000000), (3649197719/2000000000), (-4578125000/23947860027), 2⟩],
   (-68480277334594854847326782260513362711/111891966060217129375468750000000000000)⟩

theorem checked12 : input12.check 16 strip247Cell12 strip247Box2.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨5, (247/840), (31/105), (-5/8), (-5948328061/10000000000), (3649197719/2000000000), (-4578125000/23947860027), 2⟩],
   [⟨5, (247/840), (31/105), (-1/2), (-930634081/2000000000), (3649197719/2000000000), (-2937500000/23947860027), 2⟩],
   (-5179867340527687500000/13606063072922402932057)⟩

theorem checked13 : input13.check 16 strip247Cell13 strip247Box2.domain := by decide +kernel

def input14 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨5, (247/840), (31/105), (-1/2), (-930634081/2000000000), (3649197719/2000000000), (-2937500000/23947860027), 2⟩],
   [⟨5, (247/840), (31/105), (-3/8), (-3347087487/10000000000), (3649197719/2000000000), (-1296875000/23947860027), 2⟩],
   (-2039886592364250000000/13606063072922402932057)⟩

theorem checked14 : input14.check 16 strip247Cell14 strip247Box2.domain := by decide +kernel

def input15 : CountLeafInput :=
  ⟨(25/32),
   [(3/2)],
   [⟨5, (247/840), (31/105), (-3/8), (-3347087487/10000000000), (3649197719/2000000000), (-1296875000/23947860027), 2⟩],
   [⟨5, (247/840), (31/105), (-5/16), (-672960769/2500000000), (3649197719/2000000000), (-476562500/23947860027), 2⟩],
   (-444168489635226562500/13606063072922402932057)⟩

theorem checked15 : input15.check 16 strip247Cell15 strip247Box2.domain := by decide +kernel

def input16 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨5, (247/840), (31/105), (-5/16), (-672960769/2500000000), (3649197719/2000000000), (-476562500/23947860027), 2⟩],
   [⟨5, (247/840), (31/105), (-1/4), (-2036151903/10000000000), (3649197719/2000000000), (500000000000000000000/34833250956008708312739), 2⟩],
   (335118000000/3512324093759)⟩

theorem checked16 : input16.check 16 strip247Cell16 strip247Box2.domain := by decide +kernel

def input17 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨5, (247/840), (31/105), (-1/4), (-2036151903/10000000000), (3649197719/2000000000), (500000000000000000000/34833250956008708312739), 2⟩],
   [⟨5, (247/840), (31/105), 0, (22991647/400000000), (3649197719/2000000000), (58000000000000000000000/383165760516095791440129), 2⟩],
   (149941135042953555357/417088486133881250000)⟩

theorem checked17 : input17.check 16 strip247Cell17 strip247Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip247Box2.domain 16)
  | 12 => some ⟨strip247Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip247Cell13, input13.certify checked13⟩
  | 14 => some ⟨strip247Cell14, input14.certify checked14⟩
  | 15 => some ⟨strip247Cell15, input15.certify checked15⟩
  | 16 => some ⟨strip247Cell16, input16.certify checked16⟩
  | 17 => some ⟨strip247Cell17, input17.certify checked17⟩
  | _ => none

theorem covers2 : strip247Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip247

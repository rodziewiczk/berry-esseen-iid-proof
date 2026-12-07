module

public import Step16.CountPlacement.Strip227

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip227

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input15 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (227/840), (19/70), (-1/4), (-1085833357/5000000000), (17787865619/10000000000), (-2593750000/7782191207), 3⟩],
   [⟨4, (227/840), (19/70), 0, (138454089/5000000000), (17787865619/10000000000), (-1500000000/7782191207), 2⟩],
   (-7921392604032038237397516340023516433/12110636582581722993203125000000000000)⟩

theorem checked15 : input15.check 16 strip227Cell15 strip227Box2.domain := by decide +kernel

def input16 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (227/840), (19/70), 0, (138454089/5000000000), (17787865619/10000000000), (-1500000000/7782191207), 2⟩],
   [⟨4, (227/840), (19/70), (1/8), (1527118087/10000000000), (17787865619/10000000000), (-953125000/7782191207), 2⟩],
   (-1061429544679000000000/2635274520369782923321)⟩

theorem checked16 : input16.check 16 strip227Cell16 strip227Box2.domain := by decide +kernel

def input17 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (227/840), (13/48), (1/8), (1631455699/10000000000), (17775607507/10000000000), (-390625000/3332926407), 2⟩],
   [⟨4, (227/840), (13/48), (3/16), (226176901/1000000000), (17775607507/10000000000), (-273437500/3332926407), 2⟩],
   (-94687667501442187500/338163594399712429649)⟩

theorem checked17 : input17.check 16 strip227Cell17 strip227Box2.domain := by decide +kernel

def input18 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (13/48), (19/70), (1/8), (813300123/5000000000), (17787865619/10000000000), (-953125000/7782191207), 2⟩],
   [⟨4, (13/48), (19/70), (3/16), (2256763113/10000000000), (17787865619/10000000000), (-679687500/7782191207), 2⟩],
   (-73563056597500000/246197071992347723)⟩

theorem checked18 : input18.check 16 strip227Cell18 strip227Box2.domain := by decide +kernel

def input19 : CountLeafInput :=
  ⟨(11/16),
   [(5/4)],
   [⟨5, (227/840), (13/48), (-13/16), (-1863773677/2500000000), (17775607507/10000000000), (-273437500/3332926407), 2⟩],
   [⟨5, (227/840), (13/48), (-3/4), (-6743827967/10000000000), (17775607507/10000000000), (-156250000/3332926407), 2⟩],
   (-1196581664517187500/7864269637202614643)⟩

theorem checked19 : input19.check 16 strip227Cell19 strip227Box2.domain := by decide +kernel

def input20 : CountLeafInput :=
  ⟨(11/16),
   [(5/4)],
   [⟨5, (13/48), (19/70), (-13/16), (-7468374713/10000000000), (17787865619/10000000000), (-679687500/7782191207), 2⟩],
   [⟨5, (13/48), (19/70), (-3/4), (-3379644391/5000000000), (17787865619/10000000000), (-406250000/7782191207), 2⟩],
   (-295346568677500000/1723379503946434061)⟩

theorem checked20 : input20.check 16 strip227Cell20 strip227Box2.domain := by decide +kernel

def input21 : CountLeafInput :=
  ⟨(11/16),
   [1],
   [⟨5, (227/840), (19/70), (-3/4), (-6862841887/10000000000), (17787865619/10000000000), (-406250000/7782191207), 2⟩],
   [⟨5, (227/840), (19/70), (-1/2), (-4016483611/10000000000), (17787865619/10000000000), (2200000000000000000000/24903011868006225752967), 2⟩],
   (137561102687235764691/386215970850315625000)⟩

theorem checked21 : input21.check 16 strip227Cell21 strip227Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip227Box2.domain 16)
  | 15 => some ⟨strip227Cell15, input15.certify checked15⟩
  | 16 => some ⟨strip227Cell16, input16.certify checked16⟩
  | 17 => some ⟨strip227Cell17, input17.certify checked17⟩
  | 18 => some ⟨strip227Cell18, input18.certify checked18⟩
  | 19 => some ⟨strip227Cell19, input19.certify checked19⟩
  | 20 => some ⟨strip227Cell20, input20.certify checked20⟩
  | 21 => some ⟨strip227Cell21, input21.certify checked21⟩
  | _ => none

theorem covers2 : strip227Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip227

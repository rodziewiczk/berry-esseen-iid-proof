module

public import Step15.CountPlacement.Strip241

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip241

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(57/64),
   [1],
   [⟨4, (241/840), (4491500443883/15625000000000), (-3/4), (-1342155579/2000000000), (2191024269/1250000000), (-10618404261276800000000/17528194150762312449683), 3⟩],
   [⟨4, (241/840), (4491500443883/15625000000000), (-1/2), (-4510528351/10000000000), (2191024269/1250000000), (-8118404261276800000000/17528194150762312449683), 3⟩],
   (-88244832303010745367427692728432437500000/63333509119964508332831549822190597956927)⟩

theorem checked3 : input3.check 15 strip241Cell3 strip241Box2.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(57/64),
   [(3/2)],
   [⟨4, (241/840), (121/420), (-1/2), (-4607243753/10000000000), (17539799253/10000000000), (-57500000000000000000000/122778594757087411894157), 3⟩],
   [⟨4, (241/840), (121/420), (-1/4), (-2261049441/10000000000), (17539799253/10000000000), (-40000000000000000000000/122778594757087411894157), 2⟩],
   (-306386057756053307915708949153117423/319793470704939104387656250000000000)⟩

theorem checked4 : input4.check 15 strip241Cell4 strip241Box2.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (241/840), (121/420), (-1/4), (-2261049441/10000000000), (17539799253/10000000000), (-40000000000000000000000/122778594757087411894157), 2⟩],
   [⟨4, (241/840), (121/420), 0, (98055911/5000000000), (17539799253/10000000000), (-22500000000000000000000/122778594757087411894157), 2⟩],
   (-86637049537901117305181481/130987405600743057157184000)⟩

theorem checked5 : input5.check 15 strip241Cell5 strip241Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip241Box2.domain 15)
  | 3 => some ⟨strip241Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip241Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip241Cell5, input5.certify checked5⟩
  | _ => none

theorem covers2 : strip241Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip241

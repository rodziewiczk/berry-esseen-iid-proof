module

public import Step16.CountPlacement.Strip219

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip219

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(21/32),
   [(5/4)],
   [⟨5, (73/280), (439/1680), (-11/16), (-1424483349/2500000000), (17573928717/10000000000), (1381250000000000000000/18452625156004613156289), 2⟩],
   [⟨5, (73/280), (439/1680), (-5/8), (-2476606821/5000000000), (17573928717/10000000000), (2037500000000000000000/18452625156004613156289), 2⟩],
   (2653017500000/5528413653897)⟩

theorem checked5 : input5.check 16 strip219Cell5 strip219Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(21/32),
   [(5/4)],
   [⟨5, (439/1680), (11/42), (-11/16), (-2860956693/5000000000), (3517368631/2000000000), (25625000000000000000000/369323706276092330926569), 2⟩],
   [⟨5, (439/1680), (11/42), (-5/8), (-4979263981/10000000000), (3517368631/2000000000), (38750000000000000000000/369323706276092330926569), 2⟩],
   (1092484680000000/2393564697637021)⟩

theorem checked6 : input6.check 16 strip219Cell6 strip219Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(21/32),
   [(3/2)],
   [⟨5, (73/280), (11/42), (-5/8), (-5080654169/10000000000), (3517368631/2000000000), (38750000000000000000000/369323706276092330926569), 2⟩],
   [⟨5, (73/280), (11/42), (-1/2), (-900202241/2500000000), (3517368631/2000000000), (65000000000000000000000/369323706276092330926569), 2⟩],
   (558530000000/721097433117)⟩

theorem checked7 : input7.check 16 strip219Cell7 strip219Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(21/32),
   [(7/4)],
   [⟨5, (73/280), (11/42), (-1/2), (-900202241/2500000000), (3517368631/2000000000), (65000000000000000000000/369323706276092330926569), 2⟩],
   [⟨5, (73/280), (11/42), 0, (51395903/250000000), (3517368631/2000000000), (170000000000000000000000/369323706276092330926569), 3⟩],
   (29587669230504440461/18428045512990000000)⟩

theorem checked8 : input8.check 16 strip219Cell8 strip219Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip219Box1.domain 16)
  | 5 => some ⟨strip219Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip219Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip219Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip219Cell8, input8.certify checked8⟩
  | _ => none

theorem covers1 : strip219Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip219

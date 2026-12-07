module

public import Step16.CountPlacement.Strip227

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip227

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input25 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (227/840), (4324931127851453/16000000000000000), (3/16), (2354678823/10000000000), (3552951899/2000000000), (-137431127851453/1776475949200000), 2⟩],
   [⟨4, (227/840), (4324931127851453/16000000000000000), (7/32), (667716157/2500000000), (3552951899/2000000000), (-106181127851453/1776475949200000), 2⟩],
   (-26081392276860978602443918274206117878428000000/120348771319116718173193729122994799895452872459)⟩

theorem checked25 : input25.check 16 strip227Cell25 strip227Box5.domain := by decide +kernel

def input26 : CountLeafInput :=
  ⟨(11/16),
   [(5/4)],
   [⟨5, (227/840), (13/48), (-25/32), (-3549831421/5000000000), (17775607507/10000000000), (-214843750/3332926407), 2⟩],
   [⟨5, (227/840), (13/48), (-3/4), (-6743827967/10000000000), (17775607507/10000000000), (-156250000/3332926407), 2⟩],
   (-572608470667627717192465627833137148889/3767361015875588700450000000000000000000)⟩

theorem checked26 : input26.check 16 strip227Cell26 strip227Box5.domain := by decide +kernel

def input27 : CountLeafInput :=
  ⟨(11/16),
   [(5/4)],
   [⟨5, (13/48), (19/70), (-25/32), (-7114049031/10000000000), (17787865619/10000000000), (-542968750/7782191207), 2⟩],
   [⟨5, (13/48), (19/70), (-3/4), (-3379644391/5000000000), (17787865619/10000000000), (-406250000/7782191207), 2⟩],
   (-2642410412039759065403067409369295617/15428166187415134156250000000000000000)⟩

theorem checked27 : input27.check 16 strip227Cell27 strip227Box5.domain := by decide +kernel

def input28 : CountLeafInput :=
  ⟨(11/16),
   [(5/4)],
   [⟨5, (227/840), (19/70), (-3/4), (-6862841887/10000000000), (17787865619/10000000000), (-406250000/7782191207), 2⟩],
   [⟨5, (227/840), (19/70), (-1/2), (-4016483611/10000000000), (17787865619/10000000000), (2200000000000000000000/24903011868006225752967), 2⟩],
   (275365448728014048327/772431941700631250000)⟩

theorem checked28 : input28.check 16 strip227Cell28 strip227Box5.domain := by decide +kernel

def lookup5 : ℕ → Option (CertifiedRectangle strip227Box5.domain 16)
  | 25 => some ⟨strip227Cell25, input25.certify checked25⟩
  | 26 => some ⟨strip227Cell26, input26.certify checked26⟩
  | 27 => some ⟨strip227Cell27, input27.certify checked27⟩
  | 28 => some ⟨strip227Cell28, input28.certify checked28⟩
  | _ => none

theorem covers5 : strip227Box5.checkLeaves lookup5 := by decide +kernel

end Sharp.Step16.Leaves.Strip227

module

public import Step15.Cover.Strip392

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip392Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(7/15), (131/280)⟩, ⟨(-1/2), 0⟩, strip392From0.certified 0 (by decide +kernel)⟩

def strip392Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(7/15), (131/280)⟩, ⟨0, (1/2)⟩, strip392From0.certified 1 (by decide +kernel)⟩

def strip392Box0 : CountCover :=
  ⟨⟨⟨(7/15), (131/280)⟩, ⟨(-737/1000), (63249/100000)⟩, (101/5000), (49217/50000), (30667/100000), (31949/100000), (1833/100000), (101/5000), (1408699561123/1400000000000), ⟨(997775303/2000000000), (1250783513/2500000000)⟩, ⟨(-921827449081/2500000000000), (79110806413737/250000000000000)⟩⟩,
   [⟨⟨(7/15), (131/280)⟩, [strip392Cell0, strip392Cell1]⟩]⟩

theorem strip392Box0_checked : strip392Box0.check 15 = true := by decide +kernel

def strip392Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip392Box0, strip392Box0_checked⟩]

end Sharp.Step15.CountPlacement

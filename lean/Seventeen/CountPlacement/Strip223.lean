module

public import Seventeen.Cover.Strip223

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip223Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(223/840), (4/15)⟩, ⟨(-1/2), 0⟩, strip223From0.certified 0 (by decide +kernel)⟩

def strip223Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(223/840), (4/15)⟩, ⟨0, (1/8)⟩, strip223From0.certified 1 (by decide +kernel)⟩

def strip223Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(223/840), (4/15)⟩, ⟨(1/8), (3/16)⟩, strip223From0.certified 2 (by decide +kernel)⟩

def strip223Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(223/840), (4/15)⟩, ⟨(-1/2), 0⟩, strip223From0.certified 3 (by decide +kernel)⟩

def strip223Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(223/840), (4/15)⟩, ⟨0, (1/2)⟩, strip223From0.certified 4 (by decide +kernel)⟩

def strip223Box0 : CountCover :=
  ⟨⟨⟨(223/840), (4/15)⟩, ⟨(-42633/25000), (-39509/50000)⟩, (584/3125), (2263/2500), (24917/50000), (76833/100000), (584/3125), (2703/25000), (153195447624945824297285857184165101826041908596360952202373/113499203095330072884458391058580702710466761508421750000000), ⟨(2207932193/5000000000), (1136190171/2500000000)⟩, ⟨(-48439195560243/62500000000000), (-87233193013237/250000000000000)⟩⟩,
   [⟨⟨(223/840), (4/15)⟩, [strip223Cell0, strip223Cell1, strip223Cell2]⟩]⟩

theorem strip223Box0_checked : strip223Box0.check 17 = true := by decide +kernel

def strip223Box1 : CountCover :=
  ⟨⟨⟨(223/840), (4/15)⟩, ⟨(33209/100000), (145437/100000)⟩, (4811/25000), (4511/5000), (25107/50000), (76723/100000), (4811/25000), (1393/12500), (3546478891565259090189397545985747749544619294118102090522611/2629391478350206065920599933448700995328124807960989750000000), ⟨(2207932193/5000000000), (4548357457/10000000000)⟩, ⟨(73323220197337/500000000000000), (661499463473709/1000000000000000)⟩⟩,
   [⟨⟨(223/840), (4/15)⟩, [strip223Cell3, strip223Cell4]⟩]⟩

theorem strip223Box1_checked : strip223Box1.check 17 = true := by decide +kernel

def strip223Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip223Box0, strip223Box0_checked⟩,
   ⟨strip223Box1, strip223Box1_checked⟩]

end Sharp.Seventeen.CountPlacement

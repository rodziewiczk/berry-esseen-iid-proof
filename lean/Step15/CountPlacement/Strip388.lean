module

public import Step15.Cover.Strip388

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip388Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(97/210), (389/840)⟩, ⟨(-1/2), 0⟩, strip388From0.certified 0 (by decide +kernel)⟩

def strip388Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(97/210), (389/840)⟩, ⟨0, (1/2)⟩, strip388From0.certified 1 (by decide +kernel)⟩

def strip388Box0 : CountCover :=
  ⟨⟨⟨(97/210), (389/840)⟩, ⟨(-15501/20000), (65601/100000)⟩, (609/25000), (98129/100000), (1927/6250), (33231/100000), (221/10000), (609/25000), (8468861935579/8400000000000), ⟨(997093281/2000000000), (50026197/100000000)⟩, ⟨(-775456079697/2000000000000), (3281768549397/10000000000000)⟩⟩,
   [⟨⟨(97/210), (389/840)⟩, [strip388Cell0, strip388Cell1]⟩]⟩

theorem strip388Box0_checked : strip388Box0.check 15 = true := by decide +kernel

def strip388Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip388Box0, strip388Box0_checked⟩]

end Sharp.Step15.CountPlacement

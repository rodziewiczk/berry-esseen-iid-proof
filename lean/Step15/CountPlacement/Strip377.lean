module

public import Step15.Cover.Strip377

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip377Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(377/840), (9/20)⟩, ⟨0, (1/2)⟩, strip377From0.certified 0 (by decide +kernel)⟩

def strip377Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(377/840), (9/20)⟩, ⟨(-1/2), 0⟩, strip377From0.certified 1 (by decide +kernel)⟩

def strip377Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(377/840), (9/20)⟩, ⟨(-1/2), 0⟩, strip377From0.certified 2 (by decide +kernel)⟩

def strip377Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(377/840), (9/20)⟩, ⟨0, (1/2)⟩, strip377From0.certified 3 (by decide +kernel)⟩

def strip377Box0 : CountCover :=
  ⟨⟨⟨(377/840), (9/20)⟩, ⟨(-87761/100000), (21347/50000)⟩, (721/20000), (97277/100000), (31409/100000), (36753/100000), (823/25000), (721/20000), (20301763867/20000000000), ⟨(62171579/125000000), (124975831/250000000)⟩, ⟨(-10968003904391/25000000000000), (2667859064357/12500000000000)⟩⟩,
   [⟨⟨(377/840), (9/20)⟩, [strip377Cell0, strip377Cell1]⟩]⟩

theorem strip377Box0_checked : strip377Box0.check 15 = true := by decide +kernel

def strip377Box1 : CountCover :=
  ⟨⟨⟨(377/840), (9/20)⟩, ⟨(42693/100000), (13407/20000)⟩, (1659/100000), (98717/100000), (29877/100000), (3451/10000), (383/25000), (1659/100000), (20301763867/20000000000), ⟨(62171579/125000000), (2493020257/5000000000)⟩, ⟨(2654291222247/12500000000000), (33423922585599/100000000000000)⟩⟩,
   [⟨⟨(377/840), (9/20)⟩, [strip377Cell2, strip377Cell3]⟩]⟩

theorem strip377Box1_checked : strip377Box1.check 15 = true := by decide +kernel

def strip377Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip377Box0, strip377Box0_checked⟩,
   ⟨strip377Box1, strip377Box1_checked⟩]

end Sharp.Step15.CountPlacement

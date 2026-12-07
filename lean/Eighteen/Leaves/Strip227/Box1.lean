module

public import Eighteen.CountPlacement.Strip227

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip227

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(13/16),
   [1],
   [⟨5, (227/840), (19/70), (-1/2), (-4622995777/10000000000), (18866880603/10000000000), (-750000000000000000000/3668560116639768884737), 2⟩],
   [⟨5, (227/840), (19/70), (-3/8), (-3356212713/10000000000), (18866880603/10000000000), (-62500000000000000000/452288233558327670721), 2⟩],
   (-1798588976319973707615036215044622648937/3727872201680800551400000000000000000000)⟩

theorem checked3 : input3.check 18 strip227Cell3 strip227Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(13/16),
   [(5/4)],
   [⟨5, (227/840), (19/70), (-3/8), (-3356212713/10000000000), (18866880603/10000000000), (-62500000000000000000/452288233558327670721), 2⟩],
   [⟨5, (227/840), (19/70), (-5/16), (-1359055001/5000000000), (18866880603/10000000000), (-1156250000000000000000/11005680349919306654211), 2⟩],
   (-2435504740224609375/6777949457601455548)⟩

theorem checked4 : input4.check 18 strip227Cell4 strip227Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (227/840), (19/70), (-5/16), (-1359055001/5000000000), (18866880603/10000000000), (-1156250000000000000000/11005680349919306654211), 2⟩],
   [⟨5, (227/840), (19/70), (-1/4), (-2077782849/10000000000), (18866880603/10000000000), (-2375000000000000000000/33017041049757919962633), 2⟩],
   (-4347448182492187500/18639361008404002757)⟩

theorem checked5 : input5.check 18 strip227Cell5 strip227Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (227/840), (19/70), (-1/4), (-2077782849/10000000000), (18866880603/10000000000), (-2375000000000000000000/33017041049757919962633), 2⟩],
   [⟨5, (227/840), (19/70), 0, (98279947/2000000000), (18866880603/10000000000), (20000000000000000000/330170410571903233563), 2⟩],
   (38203452000000/123589110672101)⟩

theorem checked6 : input6.check 18 strip227Cell6 strip227Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (227/840), (19/70), 0, (98279947/2000000000), (18866880603/10000000000), (20000000000000000000/330170410571903233563), 2⟩],
   [⟨5, (227/840), (19/70), (1/8), (442577201/2500000000), (18866880603/10000000000), (41875000000000000000/330170410571903233563), 2⟩],
   (12886199788580313867/38621597085031562500)⟩

theorem checked7 : input7.check 18 strip227Cell7 strip227Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip227Box1.domain 18)
  | 3 => some ⟨strip227Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip227Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip227Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip227Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip227Cell7, input7.certify checked7⟩
  | _ => none

theorem covers1 : strip227Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip227

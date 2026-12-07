module

public import Step15.CountPlacement.Strip293

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip293

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (293/840), (7/20), (-1/2), (-2470589069/5000000000), (9236476601/5000000000), (-2500000000000000000000/6157651067193675498483), 3⟩],
   [⟨5, (293/840), (587/1680), 0, 0, (18465687407/10000000000), (-8437500000000000000000/64629905912218121625857), 2⟩, ⟨5, (587/1680), (7/20), 0, 0, (9236476601/5000000000), (-2500000000000000000000/18472953201581026495449), 2⟩],
   (-763059194227553437021120818963014592009/1943270039604967257100000000000000000000)⟩

theorem checked2 : input2.check 15 strip293Cell2 strip293Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (293/840), (587/1680), 0, 0, (18465687407/10000000000), (-8437500000000000000000/64629905912218121625857), 2⟩, ⟨5, (587/1680), (7/20), 0, 0, (9236476601/5000000000), (-2500000000000000000000/18472953201581026495449), 2⟩],
   [⟨5, (293/840), (7/20), (1/8), (605190927/5000000000), (9236476601/5000000000), (-1250000000000000000000/18472953201581026495449), 2⟩],
   (-3563553990375000000/19432700396049672571)⟩

theorem checked3 : input3.check 15 strip293Cell3 strip293Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (293/840), (587/1680), (1/8), (130639159/1000000000), (18465687407/10000000000), (-4062500000000000000000/64629905912218121625857), 2⟩],
   [⟨5, (293/840), (587/1680), (3/16), (485199781/2500000000), (18465687407/10000000000), (-1875000000000000000000/64629905912218121625857), 2⟩],
   (-502520276691562500000/6521998736031145475011)⟩

theorem checked4 : input4.check 15 strip293Cell4 strip293Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (587/1680), (7/20), (1/8), (651305137/5000000000), (9236476601/5000000000), (-1250000000000000000000/18472953201581026495449), 2⟩],
   [⟨5, (587/1680), (7/20), (3/16), (968506899/5000000000), (9236476601/5000000000), (-625000000000000000000/18472953201581026495449), 2⟩],
   (-7182277642687500000/77792274833263069891)⟩

theorem checked5 : input5.check 15 strip293Cell5 strip293Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(29/32),
   [(-1/4), (11121/8192)],
   [⟨5, (293/840), (7/20), (3/16), (922196149/5000000000), (9236476601/5000000000), (-625000000000000000000/18472953201581026495449), 2⟩],
   [⟨5, (293/840), (7/20), (1/4), (1239564419/5000000000), (9236476601/5000000000), 0, 2⟩],
   (25133850000000/763841295479903)⟩

theorem checked6 : input6.check 15 strip293Cell6 strip293Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(29/32),
   [0],
   [⟨5, (293/840), (7/20), (1/4), (1239564419/5000000000), (9236476601/5000000000), 0, 2⟩],
   [⟨5, (293/840), (7/20), (1/2), (5010829007/10000000000), (9236476601/5000000000), (9765625000000000000/72159973458823357569), 2⟩],
   (343401941070123857901/954801619349878750000)⟩

theorem checked7 : input7.check 15 strip293Cell7 strip293Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip293Box1.domain 15)
  | 2 => some ⟨strip293Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip293Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip293Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip293Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip293Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip293Cell7, input7.certify checked7⟩
  | _ => none

theorem covers1 : strip293Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip293

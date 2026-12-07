module

public import Eighteen.CountPlacement.Strip365

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip365

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨7, (73/168), (731/1680), 0, 0, (21033849663/10000000000), (-5825000000000000000000/14723694762945048687303), 2⟩, ⟨7, (731/1680), (61/140), 0, 0, (21037139171/10000000000), (-29500000000000000000000/73629987085728441015291), 2⟩],
   [⟨7, (73/168), (61/140), (1/2), (2574250089/5000000000), (21037139171/10000000000), (-4000000000000000000000/24543329028576147005097), 2⟩],
   (-1594073955811717554830251018280362940337/3152280831154013708750000000000000000000)⟩

theorem checked0 : input0.check 18 strip365Cell0 strip365Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨8, (73/168), (61/140), (-1/2), (-5127197839/10000000000), (21037139171/10000000000), (-4000000000000000000000/24543329028576147005097), 2⟩],
   [⟨8, (73/168), (731/1680), 0, 0, (21033849663/10000000000), (146875000000000000000/1840461845739795947053), 2⟩, ⟨8, (731/1680), (61/140), 0, 0, (21037139171/10000000000), (2500000000000000000/33468175954815926443), 2⟩],
   (10472437500/35808751831)⟩

theorem checked1 : input1.check 18 strip365Cell1 strip365Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨8, (73/168), (731/1680), 0, 0, (21033849663/10000000000), (146875000000000000000/1840461845739795947053), 2⟩, ⟨8, (731/1680), (61/140), 0, 0, (21037139171/10000000000), (2500000000000000000/33468175954815926443), 2⟩],
   [⟨8, (73/168), (61/140), (1/2), (2473125643/5000000000), (21037139171/10000000000), (115000000000000000000/368149935502975190873), 3⟩],
   (8192219351541003891/13512736540000000000)⟩

theorem checked2 : input2.check 18 strip365Cell2 strip365Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip365Box0.domain 18)
  | 0 => some ⟨strip365Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip365Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip365Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip365Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip365

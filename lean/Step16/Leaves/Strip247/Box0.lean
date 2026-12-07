module

public import Step16.CountPlacement.Strip247

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip247

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨4, (247/840), (31/105), (-1/2), (-4265559173/10000000000), (3649197719/2000000000), (-16062500000/23947860027), 4⟩],
   [⟨4, (247/840), (31/105), 0, (289608457/10000000000), (3649197719/2000000000), (-9500000000/23947860027), 3⟩],
   (-1855152859926081815866406521956333/1477297502698010223880000000000000)⟩

theorem checked0 : input0.check 16 strip247Cell0 strip247Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨4, (247/840), (31/105), 0, (289608457/10000000000), (3649197719/2000000000), (-9500000000/23947860027), 3⟩],
   [⟨4, (247/840), (31/105), (1/8), (758533371/5000000000), (3649197719/2000000000), (-7859375000/23947860027), 2⟩],
   (-38629055409840000000/36932437567450255597)⟩

theorem checked1 : input1.check 16 strip247Cell1 strip247Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨4, (247/840), (31/105), (1/8), (758533371/5000000000), (3649197719/2000000000), (-7859375000/23947860027), 2⟩],
   [⟨4, (247/840), (31/105), (3/16), (2141585911/10000000000), (3649197719/2000000000), (-7039062500/23947860027), 2⟩],
   (-672523208878578750000/701716313781554856343)⟩

theorem checked2 : input2.check 16 strip247Cell2 strip247Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨5, (247/840), (31/105), (-13/16), (-1964422889/2500000000), (3649197719/2000000000), (-7039062500/23947860027), 2⟩],
   [⟨5, (247/840), (31/105), (-3/4), (-451665031/625000000), (3649197719/2000000000), (-6218750000/23947860027), 2⟩],
   (-597938331218366250000/701716313781554856343)⟩

theorem checked3 : input3.check 16 strip247Cell3 strip247Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨5, (247/840), (31/105), (-3/4), (-451665031/625000000), (3649197719/2000000000), (-6218750000/23947860027), 2⟩],
   [⟨5, (247/840), (31/105), (-1/2), (-930634081/2000000000), (3649197719/2000000000), (-2937500000/23947860027), 2⟩],
   (-116904405575050709694946623/175429078445388714085750000)⟩

theorem checked4 : input4.check 16 strip247Cell4 strip247Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip247Box0.domain 16)
  | 0 => some ⟨strip247Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip247Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip247Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip247Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip247Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip247Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip247

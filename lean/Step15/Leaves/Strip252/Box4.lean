module

public import Step15.CountPlacement.Strip252

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip252

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input24 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (3/10), (101/336), (1/8), (1492717853/10000000000), (1109892681/625000000), (-26875000000000000000000/124307980256717737969223), 2⟩],
   [⟨4, (3/10), (101/336), (3/16), (2122378869/10000000000), (1109892681/625000000), (-22500000000000000000000/124307980256717737969223), 2⟩],
   (-860440377297491009106103462376084931/1473678793794516414400000000000000000)⟩

theorem checked24 : input24.check 15 strip252Cell24 strip252Box4.domain := by decide +kernel

def input25 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (101/336), (253/840), (1/8), (1492554513/10000000000), (8884145427/5000000000), (-27500000000000000000000/124378035972362800816979), 2⟩],
   [⟨4, (101/336), (253/840), (3/16), (2122138721/10000000000), (8884145427/5000000000), (-23125000000000000000000/124378035972362800816979), 2⟩],
   (-162811449954538300721053554389080051959/271529808597514752523437500000000000000)⟩

theorem checked25 : input25.check 15 strip252Cell25 strip252Box4.domain := by decide +kernel

def input26 : CountLeafInput :=
  ⟨(23/32),
   [(5/4)],
   [⟨5, (3/10), (253/840), (-13/16), (-3925819433/5000000000), (8884145427/5000000000), (-23125000000000000000000/124378035972362800816979), 2⟩],
   [⟨5, (3/10), (253/840), (-3/4), (-89755963/125000000), (8884145427/5000000000), (-18750000000000000000000/124378035972362800816979), 2⟩],
   (-504247433398437500/1076280783351766923)⟩

theorem checked26 : input26.check 15 strip252Cell26 strip252Box4.domain := by decide +kernel

def input27 : CountLeafInput :=
  ⟨(23/32),
   [1],
   [⟨5, (3/10), (253/840), (-3/4), (-89755963/125000000), (8884145427/5000000000), (-18750000000000000000000/124378035972362800816979), 2⟩],
   [⟨5, (3/10), (253/840), (-1/2), (-4468394263/10000000000), (8884145427/5000000000), (-1250000000000000000000/124378035972362800816979), 2⟩],
   0⟩

theorem checked27 : input27.check 15 strip252Cell27 strip252Box4.domain := by decide +kernel

def input28 : CountLeafInput :=
  ⟨(23/32),
   [(7/4)],
   [⟨5, (3/10), (253/840), (-1/2), (-4468394263/10000000000), (8884145427/5000000000), (-1250000000000000000000/124378035972362800816979), 2⟩],
   [⟨5, (3/10), (253/840), 0, (911507491/10000000000), (8884145427/5000000000), (29296875000000000000/107967045138459894541), 3⟩],
   (69991076806332843/183303027760000000)⟩

theorem checked28 : input28.check 15 strip252Cell28 strip252Box4.domain := by decide +kernel

def lookup4 : ℕ → Option (CertifiedRectangle strip252Box4.domain 15)
  | 24 => some ⟨strip252Cell24, input24.certify checked24⟩
  | 25 => some ⟨strip252Cell25, input25.certify checked25⟩
  | 26 => some ⟨strip252Cell26, input26.certify checked26⟩
  | 27 => some ⟨strip252Cell27, input27.certify checked27⟩
  | 28 => some ⟨strip252Cell28, input28.certify checked28⟩
  | _ => none

theorem covers4 : strip252Box4.checkLeaves lookup4 := by decide +kernel

end Sharp.Step15.Leaves.Strip252

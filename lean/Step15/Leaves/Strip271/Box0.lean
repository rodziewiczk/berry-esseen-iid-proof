module

public import Step15.CountPlacement.Strip271

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip271

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨4, (271/840), (34/105), 0, (60560987/2000000000), (18122786049/10000000000), (-15000000000000000000000/31714875579123798750241), 3⟩],
   [⟨4, (271/840), (34/105), (1/8), (305891127/2000000000), (18122786049/10000000000), (-12812500000000000000000/31714875579123798750241), 3⟩],
   (-9827234335378084343565729545705861919/8340933399818603102143750000000000000)⟩

theorem checked0 : input0.check 15 strip271Cell0 strip271Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨4, (271/840), (181/560), (1/8), (1622653563/10000000000), (3622817781/2000000000), (-50625000000000000000000/126798622306455681890707), 3⟩],
   [⟨4, (271/840), (181/560), (3/16), (112536477/500000000), (3622817781/2000000000), (-46250000000000000000000/126798622306455681890707), 3⟩],
   (-2259915027599414062500/2073114760639629970219)⟩

theorem checked1 : input1.check 15 strip271Cell1 strip271Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨4, (181/560), (34/105), (1/8), (325957507/2000000000), (18122786049/10000000000), (-12812500000000000000000/31714875579123798750241), 3⟩],
   [⟨4, (181/560), (34/105), (3/16), (564464939/2500000000), (18122786049/10000000000), (-11718750000000000000000/31714875579123798750241), 3⟩],
   (-653811452310937500000/593705214995330817143)⟩

theorem checked2 : input2.check 15 strip271Cell2 strip271Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(13/16),
   [1],
   [⟨5, (271/840), (34/105), (-13/16), (-7942278789/10000000000), (18122786049/10000000000), (-11718750000000000000000/31714875579123798750241), 3⟩],
   [⟨5, (271/840), (34/105), (-3/4), (-7336567077/10000000000), (18122786049/10000000000), (-10625000000000000000000/31714875579123798750241), 3⟩],
   (-1329738116250585937500/1334549343970976496343)⟩

theorem checked3 : input3.check 15 strip271Cell3 strip271Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(13/16),
   [1],
   [⟨5, (271/840), (34/105), (-3/4), (-7336567077/10000000000), (18122786049/10000000000), (-10625000000000000000000/31714875579123798750241), 3⟩],
   [⟨5, (271/840), (34/105), (-1/2), (-969999401/2000000000), (18122786049/10000000000), (-6250000000000000000000/31714875579123798750241), 2⟩],
   (-2280091053240770372766639/3681515431644073093360000)⟩

theorem checked4 : input4.check 15 strip271Cell4 strip271Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip271Box0.domain 15)
  | 0 => some ⟨strip271Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip271Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip271Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip271Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip271Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip271Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip271

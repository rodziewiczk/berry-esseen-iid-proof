module

public import Seventeen.CountPlacement.Strip277

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip277

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input53 : CountLeafInput :=
  ⟨(25/32),
   [(5/4)],
   [⟨6, (277/840), (1122094212718631/3400000000000000), (-13/16), (-3943942891/5000000000), (484694501/250000000), (-384519148721050000000/1762525457781092036303), 2⟩],
   [⟨6, (277/840), (1122094212718631/3400000000000000), (-3/4), (-3621059193/5000000000), (484694501/250000000), (-189721612417450000000/1020409475557474336807), 2⟩],
   (-129487943674566551850588622404070008474500000/206907860417653305750911224694009809587784523)⟩

theorem checked53 : input53.check 17 strip277Cell53 strip277Box1.domain := by decide +kernel

def input54 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨6, (277/840), (139/420), (-3/4), (-7413233207/10000000000), (3880303773/2000000000), (-4937500000000000000000/25464493507186046530833), 2⟩],
   [⟨6, (277/840), (139/420), (-1/2), (-240121027/500000000), (3880303773/2000000000), (-1656250000000000000000/25464493507186046530833), 2⟩],
   (-4856447492864847198837795356652980184057/26123328758411258107597000000000000000000)⟩

theorem checked54 : input54.check 17 strip277Cell54 strip277Box1.domain := by decide +kernel

def input55 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨6, (277/840), (139/420), (-1/2), (-240121027/500000000), (3880303773/2000000000), (-1656250000000000000000/25464493507186046530833), 2⟩],
   [⟨6, (277/840), (139/420), 0, (440648373/10000000000), (3880303773/2000000000), (7850000000000000000000/40743189620166077938089), 2⟩],
   (6931352371477270149/20828610386965625000)⟩

theorem checked55 : input55.check 17 strip277Cell55 strip277Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip277Box1.domain 17)
  | 53 => some ⟨strip277Cell53, input53.certify checked53⟩
  | 54 => some ⟨strip277Cell54, input54.certify checked54⟩
  | 55 => some ⟨strip277Cell55, input55.certify checked55⟩
  | _ => none

theorem covers1 : strip277Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip277

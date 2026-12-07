module

public import Eighteen.CountPlacement.Strip272

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip272

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨5, (34/105), (13/40), 0, (100872843/5000000000), (397429239/200000000), (-4250000000000000000000/9935730972923652098631), 3⟩],
   [⟨5, (34/105), (13/40), (1/8), (286517057/2000000000), (397429239/200000000), (-3625000000000000000000/9935730972923652098631), 3⟩],
   (-260460600069755155874260350776992956603/220872176714332707200000000000000000000)⟩

theorem checked0 : input0.check 18 strip272Cell0 strip272Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨5, (34/105), (109/336), (1/8), (154357167/1000000000), (4965502003/2500000000), (-6250000000000000000000/17379257008931323896159), 3⟩],
   [⟨5, (34/105), (109/336), (3/16), (271425911/1250000000), (4965502003/2500000000), (-5703125000000000000000/17379257008931323896159), 2⟩],
   (-6790428452115000000/6175934914521030137)⟩

theorem checked1 : input1.check 18 strip272Cell1 strip272Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨5, (109/336), (13/40), (1/8), (193806527/1250000000), (397429239/200000000), (-3625000000000000000000/9935730972923652098631), 3⟩],
   [⟨5, (109/336), (13/40), (3/16), (43565489/200000000), (397429239/200000000), (-3312500000000000000000/9935730972923652098631), 2⟩],
   (-14461935738750000/12981043940077031)⟩

theorem checked2 : input2.check 18 strip272Cell2 strip272Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(53/64),
   [1],
   [⟨6, (34/105), (13/40), (-13/16), (-8015546941/10000000000), (397429239/200000000), (-3312500000000000000000/9935730972923652098631), 2⟩],
   [⟨6, (34/105), (13/40), (-3/4), (-3702728737/5000000000), (397429239/200000000), (-1000000000000000000000/3311910324307884032877), 2⟩],
   (-4419769654177734375/4417443534286654144)⟩

theorem checked3 : input3.check 18 strip272Cell3 strip272Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(53/64),
   [1],
   [⟨6, (34/105), (13/40), (-3/4), (-3702728737/5000000000), (397429239/200000000), (-1000000000000000000000/3311910324307884032877), 2⟩],
   [⟨6, (34/105), (13/40), (-1/2), (-245627839/500000000), (397429239/200000000), (-1750000000000000000000/9935730972923652098631), 2⟩],
   (-39634377328125000/69022555223228971)⟩

theorem checked4 : input4.check 18 strip272Cell4 strip272Box0.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨6, (34/105), (13/40), (-1/2), (-245627839/500000000), (397429239/200000000), (-1750000000000000000000/9935730972923652098631), 2⟩],
   [⟨6, (34/105), (13/40), 0, (250999/12500000), (397429239/200000000), (18750000000000000000/248393274376182857911), 2⟩],
   (471259687500/1411973716463)⟩

theorem checked5 : input5.check 18 strip272Cell5 strip272Box0.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨6, (34/105), (13/40), 0, (250999/12500000), (397429239/200000000), (18750000000000000000/248393274376182857911), 2⟩],
   [⟨6, (34/105), (13/40), (1/4), (547844069/2000000000), (397429239/200000000), (50000000000000000000/248393274376182857911), 3⟩],
   (2317026796875/2823947432926)⟩

theorem checked6 : input6.check 18 strip272Cell6 strip272Box0.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(53/64),
   [0],
   [⟨6, (34/105), (13/40), (1/4), (547844069/2000000000), (397429239/200000000), (50000000000000000000/248393274376182857911), 3⟩],
   [⟨6, (34/105), (13/40), (1/2), (5214247093/10000000000), (397429239/200000000), (81250000000000000000/248393274376182857911), 3⟩],
   (538936574218789645647/451831589268160000000)⟩

theorem checked7 : input7.check 18 strip272Cell7 strip272Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip272Box0.domain 18)
  | 0 => some ⟨strip272Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip272Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip272Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip272Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip272Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip272Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip272Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip272Cell7, input7.certify checked7⟩
  | _ => none

theorem covers0 : strip272Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip272

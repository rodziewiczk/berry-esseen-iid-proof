module

public import Step15.CountPlacement.Strip237

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip237

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input11 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (79/280), (17/60), (-1/4), (-2239981737/10000000000), (4363078997/2500000000), (-5000000000000000000000/17452315985603729308477), 2⟩],
   [⟨4, (79/280), (17/60), 0, (117996277/5000000000), (4363078997/2500000000), (-2500000000000000000000/17452315985603729308477), 2⟩],
   (-1179043384105443720406362832912783689/2626012321630033940078125000000000000)⟩

theorem checked11 : input11.check 15 strip237Cell11 strip237Box3.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (79/280), (17/60), 0, (117996277/5000000000), (4363078997/2500000000), (-2500000000000000000000/17452315985603729308477), 2⟩],
   [⟨4, (79/280), (17/60), (1/8), (1494748923/10000000000), (4363078997/2500000000), (-1250000000000000000000/17452315985603729308477), 2⟩],
   (-7053309067500000000/33612957716864434433)⟩

theorem checked12 : input12.check 15 strip237Cell12 strip237Box3.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (79/280), (95/336), (1/8), (1593548733/10000000000), (3488242521/2000000000), (-812500000000000000000/12208848822264620426677), 2⟩],
   [⟨4, (79/280), (95/336), (3/16), (44526479/200000000), (3488242521/2000000000), (-375000000000000000000/12208848822264620426677), 2⟩],
   (-27653159832812500000/313159927723216429439)⟩

theorem checked13 : input13.check 15 strip237Cell13 strip237Box3.domain := by decide +kernel

def input14 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (95/336), (17/60), (1/8), (1587068359/10000000000), (4363078997/2500000000), (-1250000000000000000000/17452315985603729308477), 2⟩],
   [⟨4, (95/336), (17/60), (3/16), (2219716003/10000000000), (4363078997/2500000000), (-625000000000000000000/17452315985603729308477), 2⟩],
   (-3074717349450000000/29078732927550017999)⟩

theorem checked14 : input14.check 15 strip237Cell14 strip237Box3.domain := by decide +kernel

def input15 : CountLeafInput :=
  ⟨(43/64),
   [(5/4)],
   [⟨5, (79/280), (95/336), (-13/16), (-1856313127/2500000000), (3488242521/2000000000), (-375000000000000000000/12208848822264620426677), 2⟩],
   [⟨5, (79/280), (95/336), (-3/4), (-6692641037/10000000000), (3488242521/2000000000), (19531250000000000000/3815265257805894087573), 2⟩],
   (35350000000/904585454949)⟩

theorem checked15 : input15.check 15 strip237Cell15 strip237Box3.domain := by decide +kernel

def input16 : CountLeafInput :=
  ⟨(43/64),
   [(5/4)],
   [⟨5, (95/336), (17/60), (-13/16), (-3720211587/5000000000), (4363078997/2500000000), (-625000000000000000000/17452315985603729308477), 2⟩],
   [⟨5, (95/336), (17/60), (-3/4), (-6709974723/10000000000), (4363078997/2500000000), 0, 2⟩],
   (40214160000/2062061862167)⟩

theorem checked16 : input16.check 15 strip237Cell16 strip237Box3.domain := by decide +kernel

def input17 : CountLeafInput :=
  ⟨(43/64),
   [1],
   [⟨5, (79/280), (17/60), (-3/4), (-3404041219/5000000000), (4363078997/2500000000), 0, 2⟩],
   [⟨5, (79/280), (17/60), (-1/2), (-972272669/2500000000), (4363078997/2500000000), (19531250000000000000/136346218667822022057), 2⟩],
   (221640626040381877/565365909343125000)⟩

theorem checked17 : input17.check 15 strip237Cell17 strip237Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip237Box3.domain 15)
  | 11 => some ⟨strip237Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip237Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip237Cell13, input13.certify checked13⟩
  | 14 => some ⟨strip237Cell14, input14.certify checked14⟩
  | 15 => some ⟨strip237Cell15, input15.certify checked15⟩
  | 16 => some ⟨strip237Cell16, input16.certify checked16⟩
  | 17 => some ⟨strip237Cell17, input17.certify checked17⟩
  | _ => none

theorem covers3 : strip237Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip237

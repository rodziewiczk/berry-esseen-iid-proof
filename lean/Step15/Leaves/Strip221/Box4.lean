module

public import Step15.CountPlacement.Strip221

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip221

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input50 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨4, (221/840), (131958799152473/500000000000000), 0, (607563293/10000000000), (17070373441/10000000000), (12886257945565625000/533449170148049145999), 2⟩],
   [⟨4, (221/840), (131958799152473/500000000000000), (1/8), (944182127/5000000000), (17070373441/10000000000), (402703549965625000/4135264884868598031), 2⟩],
   (16755900000000/40156313754349)⟩

theorem checked50 : input50.check 15 strip221Cell50 strip221Box4.domain := by decide +kernel

def input51 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨4, (221/840), (37/140), (1/8), (364904017/2000000000), (17078002321/10000000000), (39062500000000000000/415090334249243967993), 2⟩],
   [⟨4, (221/840), (37/140), (3/16), (1230919639/5000000000), (17078002321/10000000000), (488281250000000000000/3735813008243195711937), 2⟩],
   (22620465000000/40156313754349)⟩

theorem checked51 : input51.check 15 strip221Cell51 strip221Box4.domain := by decide +kernel

def input52 : CountLeafInput :=
  ⟨(39/64),
   [(5/4)],
   [⟨5, (221/840), (37/140), (-13/16), (-686487919/1000000000), (17078002321/10000000000), (488281250000000000000/3735813008243195711937), 2⟩],
   [⟨5, (221/840), (37/140), (-3/4), (-6057133861/10000000000), (17078002321/10000000000), (625000000000000000000/3735813008243195711937), 2⟩],
   (1675590000000/2362136103197)⟩

theorem checked52 : input52.check 15 strip221Cell52 strip221Box4.domain := by decide +kernel

def input53 : CountLeafInput :=
  ⟨(39/64),
   [(3/2)],
   [⟨5, (221/840), (37/140), (-3/4), (-6057133861/10000000000), (17078002321/10000000000), (625000000000000000000/3735813008243195711937), 2⟩],
   [⟨5, (221/840), (37/140), (-1/2), (-180356667/625000000), (17078002321/10000000000), (390625000000000000000/1245271002747731903979), 3⟩],
   (51943290000000/40156313754349)⟩

theorem checked53 : input53.check 15 strip221Cell53 strip221Box4.domain := by decide +kernel

def input54 : CountLeafInput :=
  ⟨(39/64),
   [(3/2)],
   [⟨5, (221/840), (37/140), (-1/2), (-180356667/625000000), (17078002321/10000000000), (390625000000000000000/1245271002747731903979), 3⟩],
   [⟨5, (221/840), (37/140), 0, (1478501801/5000000000), (17078002321/10000000000), (2265625000000000000000/3735813008243195711937), 4⟩],
   (84040280320734964611/50195392192936250000)⟩

theorem checked54 : input54.check 15 strip221Cell54 strip221Box4.domain := by decide +kernel

def lookup4 : ℕ → Option (CertifiedRectangle strip221Box4.domain 15)
  | 50 => some ⟨strip221Cell50, input50.certify checked50⟩
  | 51 => some ⟨strip221Cell51, input51.certify checked51⟩
  | 52 => some ⟨strip221Cell52, input52.certify checked52⟩
  | 53 => some ⟨strip221Cell53, input53.certify checked53⟩
  | 54 => some ⟨strip221Cell54, input54.certify checked54⟩
  | _ => none

theorem covers4 : strip221Box4.checkLeaves lookup4 := by decide +kernel

end Sharp.Step15.Leaves.Strip221

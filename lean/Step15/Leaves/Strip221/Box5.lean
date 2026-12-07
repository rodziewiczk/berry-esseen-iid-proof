module

public import Step15.CountPlacement.Strip221

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip221

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input55 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨4, (221/840), (131958799152473/500000000000000), 0, (607563293/10000000000), (17070373441/10000000000), (12886257945565625000/533449170148049145999), 2⟩],
   [⟨4, (221/840), (131958799152473/500000000000000), (1/8), (944182127/5000000000), (17070373441/10000000000), (402703549965625000/4135264884868598031), 2⟩],
   (16755900000000/40156313754349)⟩

theorem checked55 : input55.check 15 strip221Cell55 strip221Box5.domain := by decide +kernel

def input56 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨4, (221/840), (37/140), (1/8), (364904017/2000000000), (17078002321/10000000000), (39062500000000000000/415090334249243967993), 2⟩],
   [⟨4, (221/840), (37/140), (3/16), (1230919639/5000000000), (17078002321/10000000000), (488281250000000000000/3735813008243195711937), 2⟩],
   (22620465000000/40156313754349)⟩

theorem checked56 : input56.check 15 strip221Cell56 strip221Box5.domain := by decide +kernel

def input57 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨4, (221/840), (443/1680), (3/16), (2565264629/10000000000), (17065658893/10000000000), (39062500000000000000/287162529451102651689), 2⟩],
   [⟨4, (221/840), (443/1680), (1/4), (63991319/200000000), (17065658893/10000000000), (214843750000000000000/1244370960954778157319), 2⟩],
   (1675590000000/2362136103197)⟩

theorem checked57 : input57.check 15 strip221Cell57 strip221Box5.domain := by decide +kernel

def input58 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨4, (443/1680), (37/140), (3/16), (2550710741/10000000000), (17078002321/10000000000), (488281250000000000000/3735813008243195711937), 2⟩],
   [⟨4, (443/1680), (37/140), (1/4), (1592494533/5000000000), (17078002321/10000000000), (625000000000000000000/3735813008243195711937), 2⟩],
   (10498950000000/15282477674281)⟩

theorem checked58 : input58.check 15 strip221Cell58 strip221Box5.domain := by decide +kernel

def input59 : CountLeafInput :=
  ⟨(39/64),
   [(3/2)],
   [⟨5, (221/840), (37/140), (-3/4), (-6057133861/10000000000), (17078002321/10000000000), (625000000000000000000/3735813008243195711937), 2⟩],
   [⟨5, (221/840), (37/140), (-1/2), (-180356667/625000000), (17078002321/10000000000), (390625000000000000000/1245271002747731903979), 3⟩],
   (51943290000000/40156313754349)⟩

theorem checked59 : input59.check 15 strip221Cell59 strip221Box5.domain := by decide +kernel

def input60 : CountLeafInput :=
  ⟨(39/64),
   [(3/2)],
   [⟨5, (221/840), (37/140), (-1/2), (-180356667/625000000), (17078002321/10000000000), (390625000000000000000/1245271002747731903979), 3⟩],
   [⟨5, (221/840), (37/140), 0, (1478501801/5000000000), (17078002321/10000000000), (2265625000000000000000/3735813008243195711937), 4⟩],
   (42146738829108974403/25097696096468125000)⟩

theorem checked60 : input60.check 15 strip221Cell60 strip221Box5.domain := by decide +kernel

def lookup5 : ℕ → Option (CertifiedRectangle strip221Box5.domain 15)
  | 55 => some ⟨strip221Cell55, input55.certify checked55⟩
  | 56 => some ⟨strip221Cell56, input56.certify checked56⟩
  | 57 => some ⟨strip221Cell57, input57.certify checked57⟩
  | 58 => some ⟨strip221Cell58, input58.certify checked58⟩
  | 59 => some ⟨strip221Cell59, input59.certify checked59⟩
  | 60 => some ⟨strip221Cell60, input60.certify checked60⟩
  | _ => none

theorem covers5 : strip221Box5.checkLeaves lookup5 := by decide +kernel

end Sharp.Step15.Leaves.Strip221

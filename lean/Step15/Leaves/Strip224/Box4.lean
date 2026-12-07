module

public import Step15.CountPlacement.Strip224

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip224

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input57 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨4, (4/15), (449/1680), (1/8), (1845446711/10000000000), (17139120997/10000000000), (253906250000000000000/3749182718375880256779), 2⟩],
   [⟨4, (4/15), (449/1680), (3/16), (1241011163/5000000000), (17139120997/10000000000), (390625000000000000000/3749182718375880256779), 2⟩],
   (84153515625/194575321028)⟩

theorem checked57 : input57.check 15 strip224Cell57 strip224Box4.domain := by decide +kernel

def input58 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨4, (449/1680), (15/56), (1/8), (1832619437/10000000000), (4287806409/2500000000), (39062500000000000000/625305101451220076649), 2⟩],
   [⟨4, (449/1680), (15/56), (3/16), (1234516823/5000000000), (4287806409/2500000000), (185546875000000000000/1875915304353660229947), 2⟩],
   (251338500000000/611487125692657)⟩

theorem checked58 : input58.check 15 strip224Cell58 strip224Box4.domain := by decide +kernel

def input59 : CountLeafInput :=
  ⟨(39/64),
   [(5/4)],
   [⟨5, (4/15), (449/1680), (-13/16), (-6897472093/10000000000), (17139120997/10000000000), (390625000000000000000/3749182718375880256779), 2⟩],
   [⟨5, (4/15), (449/1680), (-3/4), (-3052384879/5000000000), (17139120997/10000000000), (19531250000000000000/138858619199106676177), 2⟩],
   (28051171875/48643830257)⟩

theorem checked59 : input59.check 15 strip224Cell59 strip224Box4.domain := by decide +kernel

def input60 : CountLeafInput :=
  ⟨(5/8),
   [(5/4)],
   [⟨5, (449/1680), (15/56), (-13/16), (-1730770293/2500000000), (4287806409/2500000000), (185546875000000000000/1875915304353660229947), 2⟩],
   [⟨5, (449/1680), (15/56), (-25/32), (-203985477/312500000), (4287806409/2500000000), (24414062500000000000/208435033817073358883), 2⟩],
   (295322737500000/611487125692657)⟩

theorem checked60 : input60.check 15 strip224Cell60 strip224Box4.domain := by decide +kernel

def input61 : CountLeafInput :=
  ⟨(5/8),
   [(3/2)],
   [⟨5, (449/1680), (15/56), (-25/32), (-203985477/312500000), (4287806409/2500000000), (24414062500000000000/208435033817073358883), 2⟩],
   [⟨5, (449/1680), (15/56), (-3/4), (-766604073/1250000000), (4287806409/2500000000), (253906250000000000000/1875915304353660229947), 2⟩],
   (339306975000000/611487125692657)⟩

theorem checked61 : input61.check 15 strip224Cell61 strip224Box4.domain := by decide +kernel

def input62 : CountLeafInput :=
  ⟨(5/8),
   [(3/2)],
   [⟨5, (4/15), (15/56), (-3/4), (-6232756633/10000000000), (4287806409/2500000000), (253906250000000000000/1875915304353660229947), 2⟩],
   [⟨5, (4/15), (15/56), (-1/2), (-38891153/125000000), (4287806409/2500000000), (58593750000000000000/208435033817073358883), 3⟩],
   (56102343750/48643830257)⟩

theorem checked62 : input62.check 15 strip224Cell62 strip224Box4.domain := by decide +kernel

def input63 : CountLeafInput :=
  ⟨(5/8),
   [(3/2)],
   [⟨5, (4/15), (15/56), (-1/2), (-38891153/125000000), (4287806409/2500000000), (58593750000000000000/208435033817073358883), 3⟩],
   [⟨5, (4/15), (15/56), 0, (671190207/2500000000), (4287806409/2500000000), (1074218750000000000000/1875915304353660229947), 4⟩],
   (646011839940093333/389150642056000000)⟩

theorem checked63 : input63.check 15 strip224Cell63 strip224Box4.domain := by decide +kernel

def lookup4 : ℕ → Option (CertifiedRectangle strip224Box4.domain 15)
  | 57 => some ⟨strip224Cell57, input57.certify checked57⟩
  | 58 => some ⟨strip224Cell58, input58.certify checked58⟩
  | 59 => some ⟨strip224Cell59, input59.certify checked59⟩
  | 60 => some ⟨strip224Cell60, input60.certify checked60⟩
  | 61 => some ⟨strip224Cell61, input61.certify checked61⟩
  | 62 => some ⟨strip224Cell62, input62.certify checked62⟩
  | 63 => some ⟨strip224Cell63, input63.certify checked63⟩
  | _ => none

theorem covers4 : strip224Box4.checkLeaves lookup4 := by decide +kernel

end Sharp.Step15.Leaves.Strip224

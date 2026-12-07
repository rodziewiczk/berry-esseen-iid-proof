module

public import Step16.CountPlacement.Strip233

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip233

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input26 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨5, (233/840), (39/140), (-1/2), (-1065415073/2500000000), (8965921877/5000000000), (1000000000000000000000/41840968764010460242191), 2⟩],
   [⟨5, (233/840), (39/140), (-3/8), (-2882265293/10000000000), (8965921877/5000000000), (11750000000000000000000/125522906292031380726573), 2⟩],
   (2505406000000/6030430726787)⟩

theorem checked26 : input26.check 16 strip233Cell26 strip233Box4.domain := by decide +kernel

def input27 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨5, (233/840), (39/140), (-3/8), (-2882265293/10000000000), (8965921877/5000000000), (11750000000000000000000/125522906292031380726573), 2⟩],
   [⟨5, (233/840), (39/140), (-5/16), (-1097758979/5000000000), (8965921877/5000000000), (5375000000000000000000/41840968764010460242191), 2⟩],
   (3343201000000/6030430726787)⟩

theorem checked27 : input27.check 16 strip233Cell27 strip233Box4.domain := by decide +kernel

def input28 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨5, (233/840), (467/1680), (-5/16), (-2078929093/10000000000), (17920063751/10000000000), (25187500000000000000000/188160669396047040167349), 2⟩],
   [⟨5, (233/840), (467/1680), (-1/4), (-1395349827/10000000000), (17920063751/10000000000), (31750000000000000000000/188160669396047040167349), 2⟩],
   (4180996000000/6030430726787)⟩

theorem checked28 : input28.check 16 strip233Cell28 strip233Box4.domain := by decide +kernel

def input29 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨5, (467/1680), (39/140), (-5/16), (-2101318589/10000000000), (8965921877/5000000000), (5375000000000000000000/41840968764010460242191), 2⟩],
   [⟨5, (467/1680), (39/140), (-1/4), (-354692109/2500000000), (8965921877/5000000000), (20500000000000000000000/125522906292031380726573), 2⟩],
   (1702399440000000/2537799107848327)⟩

theorem checked29 : input29.check 16 strip233Cell29 strip233Box4.domain := by decide +kernel

def input30 : CountLeafInput :=
  ⟨(23/32),
   [],
   [⟨5, (233/840), (39/140), (-1/4), (-1511838323/10000000000), (8965921877/5000000000), (20500000000000000000000/125522906292031380726573), 2⟩],
   [⟨5, (233/840), (39/140), 0, (586165879/5000000000), (8965921877/5000000000), (38000000000000000000000/125522906292031380726573), 3⟩],
   (7532176000000/6030430726787)⟩

theorem checked30 : input30.check 16 strip233Cell30 strip233Box4.domain := by decide +kernel

def input31 : CountLeafInput :=
  ⟨(23/32),
   [],
   [⟨5, (233/840), (39/140), 0, (586165879/5000000000), (8965921877/5000000000), (38000000000000000000000/125522906292031380726573), 3⟩],
   [⟨5, (233/840), (39/140), (1/2), (6156360227/10000000000), (8965921877/5000000000), (73000000000000000000000/125522906292031380726573), 4⟩],
   (7257902534512978971/4711274005302343750)⟩

theorem checked31 : input31.check 16 strip233Cell31 strip233Box4.domain := by decide +kernel

def lookup4 : ℕ → Option (CertifiedRectangle strip233Box4.domain 16)
  | 26 => some ⟨strip233Cell26, input26.certify checked26⟩
  | 27 => some ⟨strip233Cell27, input27.certify checked27⟩
  | 28 => some ⟨strip233Cell28, input28.certify checked28⟩
  | 29 => some ⟨strip233Cell29, input29.certify checked29⟩
  | 30 => some ⟨strip233Cell30, input30.certify checked30⟩
  | 31 => some ⟨strip233Cell31, input31.certify checked31⟩
  | _ => none

theorem covers4 : strip233Box4.checkLeaves lookup4 := by decide +kernel

end Sharp.Step16.Leaves.Strip233
